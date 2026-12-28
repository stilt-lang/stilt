#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Token {
    Number { value: i64 },
    Name { name: String },
    Symbol { symbol: String },
    Text { text: String },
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
        } else {
            tokens.push(Token::Symbol { symbol: word });
        }
    }
    Ok(tokens)
}
