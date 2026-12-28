pub fn matches(pattern: &str, name: &str) -> bool {
    let chars: Vec<char> = name.chars().collect();
    let mut ends = vec![false; chars.len() + 1];
    ends[0] = true;
    for p in pattern.chars() {
        let mut next = vec![p == '*' && ends[0]];
        for (i, &c) in chars.iter().enumerate() {
            next.push(if p == '*' {
                next[i] || ends[i + 1]
            } else {
                ends[i] && (p == '?' || p == c)
            });
        }
        ends = next;
    }
    ends[chars.len()]
}
