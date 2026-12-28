use std::io::read_to_string;

fn evaluate(line: &str) -> Result<i64, String> {
    let mut stack: Vec<i64> = Vec::new();
    for token in line.split_whitespace() {
        if !["+", "-", "*", "/"].contains(&token) {
            let number = token.parse().ok().filter(|_| !token.starts_with('+'));
            stack.push(number.ok_or_else(|| format!("bad token {token}"))?);
            continue;
        }
        let (Some(b), Some(a)) = (stack.pop(), stack.pop()) else {
            return Err("missing operand".to_string());
        };
        stack.push(match token {
            "+" => a + b,
            "-" => a - b,
            "*" => a * b,
            _ => a.checked_div(b).ok_or("division by zero")?,
        });
    }
    match stack[..] {
        [value] => Ok(value),
        _ => Err(format!("{} values left", stack.len())),
    }
}

fn main() {
    for line in read_to_string(std::io::stdin()).expect("standard input is text").lines() {
        match evaluate(line) {
            Ok(value) => println!("{value}"),
            Err(why) => println!("error: {why}"),
        }
    }
}
