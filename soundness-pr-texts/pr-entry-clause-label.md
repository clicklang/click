# Report an unstated entry clause value as a contract error

`owns off(a + 1, 1)` needs `a + 1` to lie in the object `a` points into. When no clause says so, Click cannot evaluate the contract's resources. It reported this as an internal error, which tells the reader that Click itself is broken.

It is now reported as a contract error, because the contract is what has to change: `requires viewable(a[0..3]);`, or owning a cell beside it, supplies the value. Only the kind of error changes: no program is newly accepted or refused.

Tests: `an_entry_clause_with_an_unstated_address_is_a_contract_error` checks two clauses that miss the statement, and that both verify once it is added.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
