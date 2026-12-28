(* The values that C holds in its memory, read and written as c.records lays them
   out: the numbers and addresses one by one, the rest part by part. *)

open Value
module L = Foreign_layout

(* The address of part [i] of [size] bytes from [at] on, wrapping as a [u64]
   does. *)
let part at i size = Int64.add at (Int64.mul i size)

(* The bytes of [n] values of [size] bytes. One count too large for a block ends
   the run as running out of memory does. *)
let bytes n size =
  let n = Int64.of_int n in
  if size <> 0L && n > Int64.div (Int64.of_int max_int) size then
    raise Out_of_memory
  else Int64.to_int (Int64.mul n size)

let count n =
  if n > Int64.of_int max_int then raise Out_of_memory else Int64.to_int n

let rec read (layout : L.t) at =
  match layout.form with
  | Scalar t -> Foreign.read t at
  | Elements (elem, n) -> List (Vec.of_list (read_list elem at n))
  | Members (item, fields) ->
      Record
        (item, List.map (fun (f, o, l) -> (f, read l (Int64.add at o))) fields)

and read_list (elem : L.t) at n =
  List.init
    (count (max n 0L))
    (fun i -> read elem (part at (Int64.of_int i) elem.size))

(* The fields, over memory that holds zeros. *)
let rec fill (layout : L.t) at v =
  match (layout.form, v) with
  | Scalar t, _ -> Foreign.write t at v
  | Elements (elem, _), List xs -> fill_list elem at (Vec.to_list xs)
  | Members (_, fields), Record (_, values) ->
      List.iter
        (fun (f, o, l) -> fill l (Int64.add at o) (List.assoc f values))
        fields
  | _ -> invalid_arg "Foreign_values.fill"

and fill_list (elem : L.t) at xs =
  List.iteri (fun i x -> fill elem (part at (Int64.of_int i) elem.size) x) xs

let write (layout : L.t) at v =
  Foreign.clear at (bytes 1 layout.size);
  fill layout at v

let lend (elem : L.t) xs =
  let buffer = Foreign.alloc (bytes (List.length xs) elem.size) in
  fill_list elem buffer xs;
  buffer

let rec zero (layout : L.t) =
  match layout.form with
  | Scalar t -> Foreign.zero t
  | Elements (elem, n) ->
      let x = zero elem in
      List (Vec.of_list (List.init (count n) (fun _ -> x)))
  | Members (item, fields) ->
      Record (item, List.map (fun (f, _, l) -> (f, zero l)) fields)
