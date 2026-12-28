# Lower a long `or` without assuming its negated prefix again

Each right operand of `or` is lowered where the operands before it fail. `a or b or c` is left-associated, so every operand assumed the negation of the whole prefix from scratch, and unit propagation derived and stored every shorter prefix each time. Now the chain is walked once, as `and` chains already are, and each path carries its contexts along.

A `requires` with n alternatives, debug build:

| n | before | after |
|---|---|---|
| 25 | 1.1 s | 0.5 s |
| 50 | 3.6 s | 0.6 s |
| 100 | 17.9 s | 1.0 s |
| 200 | 113 s (with one more read) | 2.1 s |

Deterministic work in the new test goes from 5,153 / 67,513 / 1,998,873 to 3,351 / 13,863 / 55,911 units. An `ensures` with 100 alternatives that ran out of its work budget now verifies.

One difference: an operand is lowered knowing `not a` and `not b`, but no longer also the single fact `not (a or b)`. No program was found where this matters: 900 generated programs with 2 to 5 operands (divisions, reads, quantifiers, nested `or`) give the same verdict and the same message as before.

An operand that owes an obligation still copies the operands before it into that obligation, as before, so chains where every operand divides or reads remain quadratic in size.

Design check
- Part: lowering of specification propositions (fast)
- Why this part: the cost is in how `or` is lowered; no reasoning is added
- Fast: no lookup is added. Each operand extends two persistent contexts by its own facts and its own negation. Scaling test `disjunction_chains_scale_with_their_length`, at 8, 32 and 128 operands
- Slow: not touched
- Fact-stable: the facts read are the same kind as before, the negations of the earlier operands. `click audit fact-stability` gives the same counts before and after on the 612 mdtests that use `or`
- Failure: unchanged

`scripts/check.sh` and Clippy passed before the latest merge with master. The nightly suite and integrations were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
