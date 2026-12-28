use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Line {
    pub name: String,
    pub count: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Product {
    pub price: i64,
    pub left: i64,
}

pub fn checkout(
    basket: &[Line],
    shelf: &HashMap<String, Product>,
    coupon: Option<String>,
) -> Result<i64, String> {
    if basket.is_empty() {
        return Err("empty basket".to_string());
    }
    let mut asked: HashMap<&str, i64> = HashMap::new();
    let mut total = 0;
    for Line { name, count } in basket {
        let product = shelf.get(name).ok_or_else(|| format!("unknown product: {name}"))?;
        if *count < 1 {
            return Err(format!("bad count: {name}"));
        }
        let taken = asked.entry(name).or_default();
        *taken += count;
        if *taken > product.left {
            return Err(format!("out of stock: {name}"));
        }
        total += count * product.price;
    }
    match coupon.as_deref() {
        None => Ok(total),
        Some("HALF") => Ok(total / 2),
        Some("TEN") => Ok((total - 1000).max(0)),
        Some(code) => Err(format!("unknown coupon: {code}")),
    }
}
