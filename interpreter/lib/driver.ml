(* A source file read whole, or a part at a time if it has a syntax error
   (errors.syntax-errors and errors.parts), with the warnings about its comments, the syntax errors
   that its parts report and the text in which each holds back the others, the
   extents of its items, and the names of what its parts that break declare
   with an error. *)
type read = {
  source : Program.source;
  tree : Ast.module_;
  comments : Diagnostic.t list;
  reports : Syntax_recovery.report list;
  extents : Syntax_parts.extent list Lazy.t;
  broken : Ast.loc list;
  unreadable : bool;
}

let read ?native (src : Program.source) =
  let file = src.file in
  match Syntax.parse ?native ~file src.text with
  | Ok (tree, comments) ->
      {
        source = src;
        tree;
        comments;
        reports = [];
        extents = lazy (Syntax_parts.extents (Syntax.placed ~file src.text));
        broken = [];
        unreadable = false;
      }
  | Error _ ->
      let r = Syntax_recovery.read ~file src.text in
      {
        source = src;
        tree = r.module_;
        comments = Syntax.comment_warnings ~file r.comments;
        reports = r.reports;
        extents = Lazy.from_val r.extents;
        broken = r.broken;
        unreadable = r.unreadable;
      }

let syntax_errors reads =
  List.concat_map
    (fun r -> List.map (fun (p : Syntax_recovery.report) -> p.error) r.reports)
    reads

let parse ?native sources =
  let reads = List.map (read ?native) sources in
  match syntax_errors reads with
  | [] -> Ok (List.map (fun r -> (r.source, r.tree)) reads)
  | errors -> Error errors

let parse_std () =
  match parse ~native:true (Program.std ()) with
  | Ok modules -> modules
  | Error errors ->
      failwith
        ("the standard library has syntax errors: "
        ^ String.concat "; " (List.map Diagnostic.to_string errors))

(* The standard library's trees, and whether its bodies were checked when they
   were parsed. *)
type std = { modules : Resolve.parsed list; checked : bool }

(* The standard library's trees, without its doc examples, as an executable
   was built with them, if it was. *)
let snapshot = ref None
let use_std_snapshot data = snapshot := Some data

(* Parsing the library is most of the work of a command on a small program,
   so a command reads the trees it was built with, whose bodies were checked
   then, but for [test --std], which checks the doc examples that the trees
   leave out. [Marshal] reads only what [std_snapshot] wrote: the build links
   the snapshot into this executable, from a run of the same code, so the
   bytes have the type they are read at, and nothing reads them from outside. *)
let std =
  lazy
    (match !snapshot with
    | Some data when not (Program.reads_std_examples ()) ->
        {
          modules = (Marshal.from_string data 0 : Resolve.parsed list);
          checked = true;
        }
    | _ -> { modules = parse_std (); checked = false })

(* What checking a program finds: the diagnostics it reports, its errors with
   every row read as it is written, which decide how it runs
   (errors.rows-that-lack-a-raise), and the program that the evaluator runs. *)
type found = {
  reported : Diagnostic.t list;
  errors : Diagnostic.t list;
  checked : Env.t * Hir.program * Tast.program;
}

(* The package of each module of the program, by its name. *)
let package_of_module sources (hir : Hir.program) =
  let by_file = Hashtbl.create 16 in
  List.iter
    (fun (src : Program.source) -> Hashtbl.replace by_file src.file src.package)
    sources;
  let by_name = Hashtbl.create 16 in
  List.iter
    (fun (m : Hir.module_) ->
      if not m.std then
        Option.iter
          (Hashtbl.replace by_name m.name)
          (Hashtbl.find_opt by_file m.file))
    hir;
  Hashtbl.find_opt by_name

(* Checks the bodies of a program: what each reports, what each has against the
   rows as they are written, the diagnostics that involve several bodies, and
   the program that the evaluator runs. *)
let check_bodies ~std ~text sources env (program : Hir.program) =
  let elaborated, bodies, cycles = Check.check env program in
  let facts = Phases.facts env program elaborated in
  let check_later ~std env hir elaborated bodies =
    let later, copies = Phases.check ~std ~text facts env hir elaborated in
    let of_body (b : Raising_rows.body) =
      {
        b with
        later = Option.value (List.assoc_opt (b.file, b.at) later) ~default:[];
      }
    in
    (List.map of_body bodies, copies)
  in
  let written, copies = check_later ~std env program elaborated bodies in
  let own = List.filter (fun (m : Hir.module_) -> not m.std) program in
  let part = lazy (Body_parts.index own) in
  let part_of (b : Raising_rows.body) = Lazy.force part (b.file, b.at) in
  let recheck env kept bodies =
    let alone b = Option.map (fun p -> p.Body_parts.module_) (part_of b) in
    let elaborated, again, _ =
      Check.check ~kept env (List.filter_map alone bodies)
    in
    fst (check_later ~std:false env own elaborated again)
  in
  let package = package_of_module sources program in
  let owned (b : Raising_rows.body) = function
    | Env.Trait_row (trait, _) ->
        List.exists
          (fun (m : Hir.module_) ->
            m.file = b.file && package m.name = package trait.home)
          own
    | Function_row _ | Member_row _ -> true
  in
  let names b =
    Option.fold ~none:[]
      ~some:(fun p -> Lazy.force p.Body_parts.names)
      (part_of b)
  in
  let reported =
    Raising_rows.settle ~raising:Env.raising_error ~recheck ~owned ~names env
      written
  in
  (reported, written, cycles @ copies, elaborated)

(* Resolves and checks the modules that were read. *)
let pipeline ?(std = Lazy.force std) ?(host = Procs.none) packages reads =
  let unreadable =
    List.filter_map
      (fun r -> if r.unreadable then Some r.source.file else None)
      reads
  in
  let program, resolution =
    Resolve.resolve ~packages ~unreadable ~host ~std:std.modules
      (List.map (fun r -> (r.source, r.tree)) reads)
  in
  (* views.viewable-types and views.view-types: the views that declarations write, whose types
     then have the error type. *)
  let views = Views_types.declarations program in
  let program = Views_types.erase program in
  let env, declarations = Env.build program in
  let declarations = declarations @ views in
  let texts = List.map (fun r -> (r.source.file, r.source.text)) reads in
  let text file = Option.value (List.assoc_opt file texts) ~default:"" in
  let sources = List.map (fun r -> r.source) reads in
  let reported, written, several, elaborated =
    check_bodies ~std:(not std.checked) ~text sources env program
  in
  let trees = List.map (fun r -> (r.source, r.tree)) reads in
  let exports =
    Check_exports.check packages trees
    @ Check_foreign_decls.check env packages trees program
  in
  let with_bodies bodies =
    let of_body (b : Raising_rows.body) = b.errors @ b.later in
    resolution @ declarations @ exports @ several
    @ List.concat_map of_body bodies
  in
  {
    reported = with_bodies reported;
    errors = List.filter Diagnostic.is_error (with_bodies written);
    checked = (env, program, elaborated);
  }

(* The library's trees, once a program of no module of its own has checked
   all their bodies without an error. *)
let std_snapshot () =
  let std = { modules = parse_std (); checked = false } in
  match (pipeline ~std Program.single []).errors with
  | [] -> Marshal.to_string std.modules []
  | errors ->
      failwith
        ("the standard library has errors: "
        ^ String.concat "; " (List.map Diagnostic.to_string errors))

(* Whether a part with a syntax error holds back [d]: one whose text holds its
   primary span, but for E0200, which is about the file's name. *)
let held_back reads (d : Diagnostic.t) =
  let within (p : Syntax_recovery.report) =
    let at = (d.line, d.col) in
    (p.from.line, p.from.col) <= at
    && Option.fold ~none:true
         ~some:(fun (u : Ast.loc) -> at < (u.line, u.col))
         p.until
  in
  d.code <> Code.e0200
  && List.exists
       (fun r -> r.source.file = d.file && List.exists within r.reports)
       reads

(* The program with every body that has an error [Broken], as program.bodies-with-errors decides it. [errors] are all of the program's errors, reported or held
   back. *)
let marked reads errors (env, hir, elaborated) =
  Check_broken.mark env hir elaborated ~errors
    ~extents:(List.map (fun r -> (r.source.file, Lazy.force r.extents)) reads)
    ~recovered:
      (List.concat_map
         (fun r -> List.map (fun l -> (r.source.file, l)) r.broken)
         reads)

(* What the program's packages do: the program [marked], and which of its
   functions perform [io] (packages.own-effects). *)
let grants reads errors (env, hir, elaborated) =
  let program = marked reads errors (env, hir, elaborated) in
  let sources = List.map (fun r -> r.source) reads in
  (program, Grants.find env hir program (package_of_module sources hir))

(* macros.expansion-order and macros.running: a procedural macro's module, checked with the
   modules it imports as a program of its own, which calls its macros. Its
   macros are usable unless the module has an error. *)
type proc_module = { hir : Hir.program; call : Macro_run.call; usable : bool }

let module_of r = String.concat "." r.source.module_path

(* The modules that [home] imports, with [use] and [meta use], and theirs,
   which [find] gives by the package of the module that names them. *)
let closure ~find reads home =
  let imports r =
    List.filter_map
      (fun (i : Ast.item) ->
        match i.desc with
        | Use p | Meta_use p ->
            find r.source.package
              (String.concat "." (List.map (fun (n : Ast.name) -> n.desc) p))
        | _ -> None)
      r.tree.items
  in
  let rec go seen = function
    | [] -> seen
    | m :: rest when List.mem m seen -> go seen rest
    | m :: rest -> (
        match List.find_opt (fun r -> module_of r = m) reads with
        | Some r -> go (m :: seen) (imports r @ rest)
        | None -> go seen rest)
  in
  go [] [ home ]

let checked_module host packages reads home =
  let { errors; checked; _ } = pipeline ~host packages reads in
  let ill r =
    module_of r = home
    && (r.reports <> []
       || List.exists (fun (d : Diagnostic.t) -> d.file = r.source.file) errors
       )
  in
  let env, hir, _ = checked in
  let program = marked reads errors checked in
  {
    hir;
    call = Eval.caller env hir program;
    usable = not (List.exists ill reads);
  }

let host packages reads =
  let table = Hashtbl.create 4 and self = ref Procs.none in
  let proc_module ~find home =
    match Hashtbl.find_opt table home with
    | Some m -> m
    | None ->
        (* A module whose check reaches itself through a cycle, which E0206
           reports, makes no macro usable there. *)
        Hashtbl.replace table home None;
        let names = closure ~find reads home in
        let sub = List.filter (fun r -> List.mem (module_of r) names) reads in
        let m =
          if List.mem home names then
            Some (checked_module !self packages sub home)
          else None
        in
        Hashtbl.replace table home m;
        m
  in
  let source file =
    Option.map
      (fun r -> r.source.text)
      (List.find_opt (fun r -> r.source.file = file) reads)
  in
  let state ~find home name =
    match proc_module ~find home with
    | Some m when m.usable -> Macro_host.state m.hir home name
    | _ -> Procs.Unusable
  in
  let run (use : Procs.use) =
    match Hashtbl.find_opt table use.home with
    | Some (Some m) ->
        Macro_run.run m.call
          ~named:(Macro_host.named m.hir use.home)
          ~source:(source use.file) use
    | _ -> Procs.Stopped "its module isn't checked"
  in
  let read ~file path =
    match List.find_opt (fun r -> r.source.file = file) reads with
    | Some r -> Macro_files.read ~dir:(Macro_files.dir packages r.source) path
    | None -> Error "the file of this use isn't the program's"
  in
  self := { state; run; read; source };
  !self

(* The diagnostics of a program, and all its errors, reported or held back,
   with what was read and checked. *)
let analysed packages sources =
  let reads = List.map read sources in
  let { reported; errors; checked } =
    pipeline ~host:(host packages reads) packages reads
  in
  let _, granted = grants reads errors checked in
  let manifests = packages.problems @ Grants.diagnostics granted packages in
  let kept =
    List.filter
      (fun d -> not (held_back reads d))
      (reported @ List.concat_map (fun r -> r.comments) reads)
  in
  let files =
    List.map
      (fun r ->
        {
          Cause_order.path = r.source.file;
          text = r.source.text;
          extents = r.extents;
        })
      reads
  in
  ( Cause_order.sort files (syntax_errors reads @ kept @ manifests),
    errors,
    (reads, checked) )

let analyse ?(packages = Program.single) sources =
  let diagnostics, _, (_, checked) = analysed packages sources in
  (diagnostics, Some checked)

let check ?packages sources = fst (analyse ?packages sources)

let for_run ?(packages = Program.single) sources =
  let diagnostics, errors, (reads, checked) = analysed packages sources in
  let env, hir, _ = checked in
  if not (List.exists Diagnostic.is_error diagnostics) then
    (* No body of a program without errors meets the error type. *)
    (diagnostics, checked)
  else
    let program, found = grants reads errors checked in
    (diagnostics, (env, hir, Grants.break found packages program))

(* The program, with only the tests, doc examples and properties of the root
   package's own modules, which [test] runs (program.running-tests). *)
let root_tests sources (program : Tast.program) =
  let root file =
    List.exists
      (fun (src : Program.source) -> src.file = file && src.package = 0)
      sources
  in
  {
    program with
    tests = List.filter (fun (t : Tast.test) -> root t.file) program.tests;
    examples =
      List.filter (fun (e : Tast.example) -> root e.file) program.examples;
    properties =
      List.filter (fun (p : Tast.property) -> root p.file) program.properties;
  }

(* The standard library's files are those under [std/] (Program.std). *)
let std_tests (program : Tast.program) =
  let std file = String.starts_with ~prefix:"std/" file in
  {
    program with
    tests = List.filter (fun (t : Tast.test) -> std t.file) program.tests;
    examples =
      List.filter (fun (e : Tast.example) -> std e.file) program.examples;
    properties =
      List.filter (fun (p : Tast.property) -> std p.file) program.properties;
  }
