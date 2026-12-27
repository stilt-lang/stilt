fn mean(samples: &[f64]) -> f64 {
    samples.iter().sum::<f64>() / samples.len().max(1) as f64
}

pub fn mean_deviation(samples: &[f64]) -> f64 {
    let middle = mean(samples);
    let distances: Vec<f64> = samples.iter().map(|x| (x - middle).abs()).collect();
    mean(&distances)
}
