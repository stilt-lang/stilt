fn spread(line: &[&str], width: usize) -> String {
    let gaps = line.len() - 1;
    if gaps == 0 {
        return line[0].to_string();
    }
    let spaces = width - line.iter().map(|w| w.chars().count()).sum::<usize>();
    let mut out = String::new();
    for (i, word) in line[..gaps].iter().enumerate() {
        out.push_str(word);
        out.push_str(&" ".repeat(spaces / gaps + usize::from(i < spaces % gaps)));
    }
    out + line[gaps]
}

pub fn justify(text: &str, width: i64) -> Vec<String> {
    let width = width as usize;
    let mut lines = Vec::new();
    let mut line: Vec<&str> = Vec::new();
    for word in text.split_whitespace() {
        let taken: usize = line.iter().map(|w| w.chars().count() + 1).sum();
        if taken + word.chars().count() > width {
            lines.push(spread(&line, width));
            line.clear();
        }
        line.push(word);
    }
    if !line.is_empty() {
        lines.push(line.join(" "));
    }
    lines
}
