# Refuse contracts that state shared memory's value from before a lock

Click accepted false claims about memory that a mutex protects. A function that only borrows a mutex could still state what the protected value was at entry:

```click
uint32 peek(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
    ensures result == old(c->value);
}
```

`peek` locks, reads `c->value` and unlocks. Another thread can write the value before the lock is taken, but Click took the first locked value for the entry value. The same happened with a payload received through an acquire load.

**The rule.** If a function owns a `mutex_use` or a `subscriber` at entry, directly or inside a resource, its contract may use entry values only of memory it owns or views then. This covers `requires`, `old(...)`, `at(...)` any point but `function.exit`, and what predicates, pure functions and clause addresses read. The message names the value and says what to do.

Proof bodies need no rule: each release already forgets the protected memory, so only a contract can carry an entry value past a lock.

**What stops verifying**

- **Contracts that state a protected value before locking**, such as `requires c->value != 0`. Put the fact in the protected resource, or drop the line if nothing uses it.
- **Some contracts about memory the function does hold**, when Click can't see that an index is in range. It follows one stated comparison and does no further arithmetic. `q[n - 1 - i]` needs `defined(n - 1 - i)` in its guard, `q[n / 2]` needs its bounds stated, and an index next to a range end like `u + h` needs the sum's bound stated.
- **Values at a point inside the body**, and a function that borrows the mutex, never locks it, and promises the value is unchanged.

No checked-in contract or proof had to change. `docs/internals/mutex-resource-contracts.md` describes the rule.

**Not covered**

- A contract that is declared but not verified is trusted, as before.
- A resource held zero times counts as held, so a false contract could pass that way. PR ___ (row 425) closes that and must merge first.

**Tests:** seven mdtests (five refused, two accepted), three unit tests with tables of accepted and refused contracts, and two scaling tests.

On master 11bbb1953e with the counted-resource fix: `scripts/check.sh` (11,438 tests and the 5 that run apart), strict Clippy, all 2,541 scaling tests, and `scripts/audit.sh fact-stability` (0 failing of 1,014,100). The nightly suite was not run.

```text
Design check
- Part: contract checking at declaration (fast)
- Why this part: the contract itself is what is unsound, so it is refused before any proof step uses it
- Fast: each read is checked once, by its address, against the memory held at entry. An index bound is one lookup in
  a map of stated comparisons, keyed by the comparison's terms; each guard extends the map of the guard around it. At
  most 8 held ranges are tried per base. Contracts without such a right stop after looking for one. Scaling tests
  `entry_reads_of_a_contract_that_can_lock_are_checked_once_each` and
  `entry_reads_bounded_by_a_rearranged_comparison_cost_one_lookup_each`, sizes 8, 16 and 32
- Slow: no change
- Fact-stable: facts only decide whether a read is covered or refused; no term changes
- Failure: "the contract of `f` uses the value `c->value` had at entry, but `f` neither owns nor views that memory
  then", with what to do instead
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
