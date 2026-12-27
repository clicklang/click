# Verify four correct programs that were refused or crashed

- A Rust function that returns both halves of a nested split, such as `v.split_at(start).1.split_at(cut)`, was refused with `signature mismatch for Vec::split_at::end_half` unless a function returning a single half came first in the unit. It now verifies on its own.
- A C contract that holds a buffer as `a[0..i]`, `a[i..i + 1]` and `a[i + 1..4]` stopped the verifier with an internal error. It now verifies, for `owns` and `views`.
- A function that owns `a[0..j + 1]` and `(a + j)[1..2]` and calls something on `a[0]` was refused with `missing resource fact owns a[0..(j + 1)]`. It now verifies. Handing the same cell back twice is still refused.
- A resource whose memory ends inside two joined pieces was refused when one of the pieces was held under a different pointer name for the same block. Click now cuts the part it needs under the name it is held by. A cell the resource already took is still refused.

Each fix has a regression test. `scripts/check.sh` and Clippy pass, and 18 nightly Rust loan and split tests pass by name. The rest of the nightly suite was not run.

Design check for the third fix, which the fourth extends: fast part. It reads only the piece the walk already selected, adds no lookup or scan, and ends the walk, so there is at most one cut per request.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
