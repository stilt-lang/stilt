const UNITS: [(char, i64); 4] = [('d', 86400), ('h', 3600), ('m', 60), ('s', 1)];

pub fn parse_duration(text: &str) -> Result<i64, String> {
    if text.is_empty() {
        return Err("empty duration".to_string());
    }
    let bad = || format!("bad duration: {text}");
    let mut rest = text;
    let mut total = 0;
    for (unit, seconds) in UNITS {
        if let Some((digits, after)) = rest.split_once(unit) {
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(bad());
            }
            total += digits.parse::<i64>().map_err(|_| bad())? * seconds;
            rest = after;
        }
    }
    if rest.is_empty() { Ok(total) } else { Err(bad()) }
}
