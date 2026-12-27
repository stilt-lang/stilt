use std::io::read_to_string;

const LEVELS: [&str; 3] = ["ERROR", "WARN", "INFO"];

/// The time, the level and the message of a line that is an entry.
fn parse(line: &str) -> Option<(&str, &str, &str)> {
    let (time, rest) = line.split_once(' ')?;
    let (level, message) = rest.split_once(' ')?;
    let parts: Vec<&str> = time.split(':').collect();
    let two_digits = |part: &&str| part.len() == 2 && part.bytes().all(|b| b.is_ascii_digit());
    let is_time = parts.len() == 3 && parts.iter().all(two_digits);
    (is_time && LEVELS.contains(&level)).then_some((time, level, message))
}

fn main() {
    let text = read_to_string(std::io::stdin()).expect("standard input is text");
    let entries: Vec<_> = text.lines().filter_map(parse).collect();
    for level in LEVELS {
        println!("{level}: {}", entries.iter().filter(|e| e.1 == level).count());
    }
    println!("skipped: {}", text.lines().count() - entries.len());
    if let Some((time, _, message)) = entries.iter().rfind(|e| e.1 == "ERROR") {
        println!("last error: {message} ({time})");
    }
}
