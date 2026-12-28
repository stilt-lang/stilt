export type Operation =
  | { kind: "Deposit"; account: string; amount: number }
  | { kind: "Withdraw"; account: string; amount: number }
  | { kind: "Transfer"; source: string; target: string; amount: number }
  | { kind: "Close"; account: string };

/** Throws an Error with the message as its text. */
export function balances(operations: Operation[]): Map<string, number> {
  const accounts = new Map<string, number>();
  const add = (account: string, amount: number) => {
    const left = (accounts.get(account) ?? 0) + amount;
    if (left < 0) throw new Error(`overdraft: ${account}`);
    accounts.set(account, left);
  };
  for (const operation of operations) {
    switch (operation.kind) {
      case "Deposit":
        add(operation.account, operation.amount);
        break;
      case "Withdraw":
        add(operation.account, -operation.amount);
        break;
      case "Transfer":
        add(operation.source, -operation.amount);
        add(operation.target, operation.amount);
        break;
      case "Close":
        if (accounts.get(operation.account) !== 0) {
          throw new Error(`can't close: ${operation.account}`);
        }
        accounts.delete(operation.account);
    }
  }
  return accounts;
}
