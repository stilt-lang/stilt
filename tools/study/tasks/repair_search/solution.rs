pub fn first_at_least(sorted: &[i64], least: i64) -> Option<i64> {
    let mut low = 0;
    let mut high = sorted.len();
    while low < high {
        let middle = (low + high) / 2;
        if sorted[middle] < least {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    (low < sorted.len()).then_some(low as i64)
}
