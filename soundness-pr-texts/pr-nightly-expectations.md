# Correct two nightly scaling tests that expect superseded steps

Two nightly scaling tests fail on master because they describe steps that have since changed. Neither failure is a growth in cost, and no bound is loosened. Only test code changes.

- `indexed_store_bounds_preparation_ignores_order_chain_length` expected one store preparation in a refused step. Since #8110 there are two: the bare step, and the form a written proof would check. The test now expects two and holds each to the bound the single one had. Measured at 16 to 64 facts, they cost about 1,288 and 829 units at every size.
- `written_fold_files_its_exchange_beside_owners_and_aliases` measured a step that has nothing left to do since #8087 and #8106 met: the kernel now files the exchange first, in "resource fold: finish prepared instance". The test now measures that operation, with the same requirements.

Tests: `scripts/check.sh` and Clippy pass. The two tests are nightly and were run by name before master was merged in. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
