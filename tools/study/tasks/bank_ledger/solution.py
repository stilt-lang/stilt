from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Deposit:
    account: str
    amount: int


@dataclass(frozen=True)
class Withdraw:
    account: str
    amount: int


@dataclass(frozen=True)
class Transfer:
    source: str
    target: str
    amount: int


@dataclass(frozen=True)
class Close:
    account: str


type Operation = Deposit | Withdraw | Transfer | Close


def balances(operations: list[Operation]) -> dict[str, int]:
    """Raises ValueError, with the message as its text."""
    accounts: dict[str, int] = {}

    def add(account: str, amount: int) -> None:
        left = accounts.get(account, 0) + amount
        if left < 0:
            raise ValueError(f"overdraft: {account}")
        accounts[account] = left

    for operation in operations:
        match operation:
            case Deposit(account, amount):
                add(account, amount)
            case Withdraw(account, amount):
                add(account, -amount)
            case Transfer(source, target, amount):
                add(source, -amount)
                add(target, amount)
            case Close(account):
                if accounts.pop(account, None) != 0:
                    raise ValueError(f"can't close: {account}")
    return accounts
