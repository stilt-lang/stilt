use std::collections::HashMap;

pub fn parse_config(text: &str) -> Result<HashMap<String, String>, String> {
    let mut config = HashMap::new();
    let mut prefix = String::new();
    for (i, line) in text.lines().map(str::trim).enumerate() {
        let n = i + 1;
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            if name.trim().is_empty() {
                return Err(format!("line {n}: empty name"));
            }
            prefix = format!("{}.", name.trim());
            continue;
        }
        let (name, value) = line
            .split_once('=')
            .ok_or_else(|| format!("line {n}: expected KEY = VALUE"))?;
        if name.trim().is_empty() {
            return Err(format!("line {n}: empty name"));
        }
        let key = format!("{prefix}{}", name.trim());
        if config.contains_key(&key) {
            return Err(format!("line {n}: duplicate key {key}"));
        }
        config.insert(key, value.trim().to_string());
    }
    Ok(config)
}
