pub fn encode_runs(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        let mut n = 1;
        while chars.next_if_eq(&c).is_some() {
            n += 1;
        }
        out.push(c);
        if n > 1 {
            out.push_str(&n.to_string());
        }
    }
    out
}
