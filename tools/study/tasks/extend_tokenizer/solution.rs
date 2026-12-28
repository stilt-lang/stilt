use std::iter::Peekable;
use std::str::Chars;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Token {
    Number { value: i64 },
    Name { name: String },
    Symbol { symbol: String },
    Text { text: String },
}

/// The rest of a text whose first quote is read.
fn read_text(chars: &mut Peekable<Chars>) -> Result<String, String> {
    let mut text = String::new();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Ok(text),
            '\\' => text.push(chars.next_if(|&d| d == '"' || d == '\\').unwrap_or('\\')),
            _ => text.push(c),
        }
    }
    Err("unterminated text".to_string())
}

pub fn tokenize(source: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = source.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_whitespace() {
            continue;
        }
        let mut word = String::from(c);
        if c.is_ascii_digit() {
            while let Some(d) = chars.next_if(char::is_ascii_digit) {
                word.push(d);
            }
            let value = word.parse().map_err(|_| "number too large")?;
            tokens.push(Token::Number { value });
        } else if c.is_ascii_alphabetic() {
            while let Some(d) = chars.next_if(char::is_ascii_alphanumeric) {
                word.push(d);
            }
            tokens.push(Token::Name { name: word });
        } else if c == '#' {
            while chars.next_if(|&d| d != '\n').is_some() {}
        } else if c == '"' {
            tokens.push(Token::Text { text: read_text(&mut chars)? });
        } else {
            if "<>=!".contains(c) {
                word.extend(chars.next_if_eq(&'='));
            }
            tokens.push(Token::Symbol { symbol: word });
        }
    }
    Ok(tokens)
}
