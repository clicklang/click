# Place an uninitialized clause under the function's requires

`consumes uninitialized((p + (j + 1))[0..1])` stopped with an internal error. The start of the clause was evaluated before any `requires` was available, so nothing showed that `j + 1` doesn't overflow. A start that doesn't evaluate on its own is now evaluated again under the function's `requires`. They only discharge its conditions; they don't change the address. A start that may still overflow is refused.

Tests: three new mdtests, covering a start the `requires` bound, one that may overflow, and a read of the cell before it is written. The full gate passes but for two slow tests that timed out and pass alone; Clippy is clean. The fact-stability and raise-lower audits have no failures on the examples and on the 727 mdtests about initialized or uninitialized memory. Checked-in design files get the same verdicts. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
