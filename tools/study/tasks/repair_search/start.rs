pub fn first_at_least(sorted: &[i64], least: i64) -> Option<i64> {
    let mut low = 0;
    let mut high = sorted.len() as i64 - 1;
    while low < high {
        let middle = (low + high) / 2;
        let found = sorted[middle as usize];
        if found == least {
            return Some(middle);
        }
        if found < least {
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    (low < sorted.len() as i64).then_some(low)
}
