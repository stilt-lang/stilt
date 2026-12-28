use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Operation {
    Deposit { account: String, amount: i64 },
    Withdraw { account: String, amount: i64 },
    Transfer { source: String, target: String, amount: i64 },
    Close { account: String },
}

fn add(accounts: &mut HashMap<String, i64>, account: &str, amount: i64) -> Result<(), String> {
    let balance = accounts.entry(account.to_string()).or_insert(0);
    *balance += amount;
    if *balance < 0 {
        return Err(format!("overdraft: {account}"));
    }
    Ok(())
}

pub fn balances(operations: &[Operation]) -> Result<HashMap<String, i64>, String> {
    let mut accounts = HashMap::new();
    for operation in operations {
        match operation {
            Operation::Deposit { account, amount } => add(&mut accounts, account, *amount)?,
            Operation::Withdraw { account, amount } => add(&mut accounts, account, -amount)?,
            Operation::Transfer { source, target, amount } => {
                add(&mut accounts, source, -amount)?;
                add(&mut accounts, target, *amount)?;
            }
            Operation::Close { account } => {
                if accounts.remove(account) != Some(0) {
                    return Err(format!("can't close: {account}"));
                }
            }
        }
    }
    Ok(accounts)
}
