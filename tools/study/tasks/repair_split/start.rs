pub fn split_bill(total: i64, weights: &[i64]) -> Vec<i64> {
    let whole: i64 = weights.iter().sum();
    let mut shares: Vec<i64> = weights.iter().map(|w| total * w / whole).collect();
    if shares.iter().sum::<i64>() < total {
        shares[0] += 1;
    }
    shares
}
