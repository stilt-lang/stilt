pub fn split_bill(total: i64, weights: &[i64]) -> Vec<i64> {
    let whole: i64 = weights.iter().sum();
    let mut shares: Vec<i64> = weights.iter().map(|w| total * w / whole).collect();
    let mut left = total - shares.iter().sum::<i64>();
    for (share, weight) in shares.iter_mut().zip(weights) {
        if left > 0 && *weight > 0 {
            *share += 1;
            left -= 1;
        }
    }
    shares
}
