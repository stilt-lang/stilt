use std::io::read_to_string;
use std::process::ExitCode;

fn main() -> ExitCode {
    let name = std::env::args().nth(1).unwrap_or_default();
    let text = read_to_string(std::io::stdin()).expect("standard input is text");
    let mut lines = text.lines();
    let header = lines.next().unwrap_or_default();
    let Some(at) = header.split(',').position(|cell| cell == name) else {
        eprintln!("no column: {name}");
        return ExitCode::FAILURE;
    };
    let sum: i64 = lines.filter_map(|l| l.split(',').nth(at)?.parse::<i64>().ok()).sum();
    println!("{sum}");
    ExitCode::SUCCESS
}
