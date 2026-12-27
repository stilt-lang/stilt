use std::fs;
use std::process::ExitCode;

const PATH: &str = "todo.txt";
const USAGE: &str = "usage: todo add TEXT | done N | list";

fn save(tasks: &[String]) {
    let text: String = tasks.iter().map(|t| format!("{t}\n")).collect();
    fs::write(PATH, text).expect("the list can be written");
}

fn run(args: &[&str]) -> Result<(), String> {
    let text = fs::read_to_string(PATH).unwrap_or_default();
    let mut tasks: Vec<String> = text.lines().map(String::from).collect();
    match args {
        ["add", text] => {
            tasks.push(format!("[ ] {text}"));
            save(&tasks);
        }
        ["done", number] => {
            let at = number.parse::<usize>().ok().and_then(|n| n.checked_sub(1));
            let task = at.and_then(|at| tasks.get_mut(at)).ok_or(format!("no task {number}"))?;
            task.replace_range(..3, "[x]");
            save(&tasks);
        }
        ["list"] => {
            for (i, task) in tasks.iter().enumerate() {
                println!("{}. {task}", i + 1);
            }
            println!("{} open", tasks.iter().filter(|t| t.starts_with("[ ]")).count());
        }
        _ => return Err(USAGE.to_string()),
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why}");
            ExitCode::from(2)
        }
    }
}
