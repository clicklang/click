Title: Take a quotient's reads in a resource argument as a plain argument does

Design check
- Part: resource-argument evaluation (fast)
- Why this part: every use of such an argument evaluates it. The change decides which leftovers count as unresolved, and which value a read of a written cell has.
- Fast: no new index and no scan of facts, state or resources. It walks the argument's own obligations and facts. Each read of a written cell is looked up by its own version and address and replaced within the argument. The existing scaling test a_specification_division_uses_only_its_own_domain (8, 32, 128 unrelated facts) passes. There is no new scaling test for the replacement.
- Slow: one caller is the search for a held resource to open. Its budget and expansion are unchanged.
- Fact-stable: the stored value is selected by the read's version, never by a fact. The held-body setting drops an obligation and does not change the term.
- Failure: "resource `tok` argument 0 has unresolved obligations", or the fold's "missing resource fact", as now

Since #8108, an argument with `/` or `%` is evaluated as a specification. That refused correct programs that verified before:

- A resource body that divides a cell it owns, such as `owns *p; owns tok(*p / 2);`. Every function holding the resource was refused.
- A contract or fold that divides a cell the function has just written. 32-bit cells were refused after every kind of store tried, 64-bit cells only after storing a literal.

Both verify again. A held body's own reads count as initialized, by the rule plain arguments already use, and a read of a written cell takes the value stored there. The division overflow check is unchanged, and a fold must still show that the cells its arguments read were written.

Without this change, the ways round are `requires defined(*p)` on a function that holds the resource, or a parameter for the quotient: `resource r(p: int32*, k: int32) { owns *p; fact *p / 2 == k; owns tok(k); }`.

Still refused, though accepted before #8108: dividing `*p` after a later store through a different pointer. Fold before that store, or use the parameter form.

No checked-in proof was broken by #8108. The one checked-in proof found with a quotient in a resource argument, cJSON's escape-run proof, verifies without this change.

Tests: four mdtests, one positive and three refusals (a wrong stored value, an unwritten cell, and `-2147483648 / -1` in a held body). The full gate and the Rust import tests pass. Clippy reports one existing finding on master (`src/kernel/tests/resource_tests.rs:742`) and nothing from this change. Nightly was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
