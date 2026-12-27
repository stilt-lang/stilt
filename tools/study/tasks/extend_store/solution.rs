use std::collections::HashMap;

pub fn run_commands(commands: &[String]) -> Vec<String> {
    let mut store: HashMap<&str, &str> = HashMap::new();
    let mut saved: Vec<HashMap<&str, &str>> = Vec::new();
    let mut answers = Vec::new();
    for command in commands {
        let words: Vec<&str> = command.split(' ').collect();
        match words[..] {
            ["SET", name, value] => {
                store.insert(name, value);
            }
            ["UNSET", name] => {
                store.remove(name);
            }
            ["GET", name] => answers.push(store.get(name).unwrap_or(&"NULL").to_string()),
            ["COUNT", value] => {
                answers.push(store.values().filter(|v| **v == value).count().to_string());
            }
            ["BEGIN"] => saved.push(store.clone()),
            ["ROLLBACK"] | ["COMMIT"] if saved.is_empty() => {
                answers.push("NO TRANSACTION".to_string());
            }
            ["ROLLBACK"] => store = saved.pop().unwrap_or_default(),
            ["COMMIT"] => saved.clear(),
            _ => panic!("unknown command: {command}"),
        }
    }
    answers
}
