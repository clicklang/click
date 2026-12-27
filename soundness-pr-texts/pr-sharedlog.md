# Repair the shared log proof

`design/concurrency-composition/shared_log.click` has not verified since #8046. At the end of `vector_push`, the proof needs the buffer to be separate from the vector's fields, which Click no longer derives there. The proof now applies the lemma that the file's other functions already use. The contract and the C are unchanged.

The pull request gate does not verify this file; the nightly test `frozen_mutex_composition_verifies` does.

## Tests

`scripts/check.sh` and the 11 `frozen` example tests, which include that one, pass. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
