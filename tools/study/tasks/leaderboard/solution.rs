use std::cmp::Reverse;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Player {
    pub name: String,
    pub score: i64,
    pub seconds: i64,
}

pub fn leaderboard(players: &[Player]) -> Vec<(i64, String)> {
    let key = |p: &Player| (Reverse(p.score), p.seconds);
    let mut ranked: Vec<(i64, String)> = players
        .iter()
        .map(|p| {
            let ahead = players.iter().filter(|q| key(q) < key(p)).count();
            (ahead as i64 + 1, p.name.clone())
        })
        .collect();
    ranked.sort();
    ranked
}
