use std::cmp::Reverse;
use std::collections::HashMap;

pub fn top_words(text: &str, count: i64) -> Vec<(String, i64)> {
    let mut counts: HashMap<String, i64> = HashMap::new();
    for word in text.split(|c: char| !c.is_ascii_alphabetic()).filter(|w| !w.is_empty()) {
        *counts.entry(word.to_ascii_lowercase()).or_default() += 1;
    }
    let mut ranked: Vec<(String, i64)> = counts.into_iter().collect();
    ranked.sort_by_key(|(word, n)| (Reverse(*n), word.clone()));
    ranked.truncate(count as usize);
    ranked
}
