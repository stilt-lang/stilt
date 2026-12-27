use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sale {
    pub region: String,
    pub units: i64,
    pub price: i64,
}

pub fn region_totals(sales: &[Sale], least: i64) -> HashMap<String, i64> {
    let mut totals = HashMap::new();
    for sale in sales {
        *totals.entry(sale.region.clone()).or_insert(0) += sale.units * sale.price;
    }
    totals.retain(|_, total| *total >= least);
    totals
}
