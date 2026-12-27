# Verify two correct programs that were refused or crashed

- A Rust function that returns both halves of a nested split, such as `v.split_at(start).1.split_at(cut)`, was refused with `signature mismatch for Vec::split_at::end_half` unless a function returning a single half came first in the unit. It now verifies on its own.
- A C contract that holds a buffer as `a[0..i]`, `a[i..i + 1]` and `a[i + 1..4]` stopped the verifier with an internal error. It now verifies, for `owns` and `views`.

Each fix has a regression test. `scripts/check.sh` and Clippy pass, and 18 nightly Rust loan and split tests pass by name. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
