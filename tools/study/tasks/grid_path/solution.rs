use std::collections::{HashSet, VecDeque};

fn find(cells: &[Vec<char>], mark: char) -> Option<(usize, usize)> {
    cells.iter().enumerate().find_map(|(r, row)| {
        row.iter().position(|&cell| cell == mark).map(|c| (r, c))
    })
}

pub fn shortest_path(grid: &[String]) -> Option<i64> {
    let cells: Vec<Vec<char>> = grid.iter().map(|row| row.chars().collect()).collect();
    let start = find(&cells, 'S')?;
    let mut seen = HashSet::from([start]);
    let mut queue = VecDeque::from([(start, 0)]);
    while let Some(((r, c), steps)) = queue.pop_front() {
        if cells[r][c] == 'E' {
            return Some(steps);
        }
        let around = [
            (r.wrapping_sub(1), c),
            (r + 1, c),
            (r, c.wrapping_sub(1)),
            (r, c + 1),
        ];
        for (r, c) in around {
            let cell = cells.get(r).and_then(|row| row.get(c)).copied().unwrap_or('#');
            if cell != '#' && seen.insert((r, c)) {
                queue.push_back(((r, c), steps + 1));
            }
        }
    }
    None
}
