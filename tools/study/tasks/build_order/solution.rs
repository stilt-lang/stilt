use std::collections::BTreeMap;

pub fn build_order(targets: &[(String, Vec<String>)]) -> Result<Vec<String>, String> {
    let mut left: BTreeMap<&String, &Vec<String>> = targets.iter().map(|(n, d)| (n, d)).collect();
    for need in targets.iter().flat_map(|(_, needs)| needs) {
        if !left.contains_key(need) {
            return Err(format!("unknown target: {need}"));
        }
    }
    let mut order = Vec::new();
    while !left.is_empty() {
        let ready = left
            .iter()
            .find(|(_, needs)| needs.iter().all(|n| !left.contains_key(n)))
            .map(|(&name, _)| name)
            .ok_or("cycle")?;
        left.remove(ready);
        order.push(ready.clone());
    }
    Ok(order)
}
