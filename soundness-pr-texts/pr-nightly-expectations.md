# Correct four nightly tests that expect superseded steps or messages

Four nightly tests fail on master because they describe steps or messages that have since changed. Only tests change. No verdict changes and no bound is loosened.

Two scaling tests:
- `indexed_store_bounds_preparation_ignores_order_chain_length` expected one store preparation in a refused step. Since #8110 there are two: the bare step, and the form a written proof would check. The test now expects two and holds each to the bound the single one had. At 16 to 64 facts they cost about 1,288 and 829 units at every size.
- `written_fold_files_its_exchange_beside_owners_and_aliases` measured a step that has nothing left to do since #8087 and #8106 met: the kernel now files the exchange first, in "resource fold: finish prepared instance". The test now measures that operation, with the same requirements.

Two mdtests, `authority_pool_control_missing_consumption` and `consumed_population_predicate_rejects_missing_consumption`: since #8121, a failure inside a `have` of a `with` body also names the tactic that holds the `have`. Both proofs are still refused for the same reason. The expected text now has the fuller location, for example `proof step tactic 11 > have body tactic 4`, and the "`deduce` could not prove the current goal" lead-in that now comes with it.

Tests: `scripts/check.sh` and Clippy passed and the four nightly tests passed by name, all before the latest merge with master. The rest of the nightly suite was not run on this branch.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
