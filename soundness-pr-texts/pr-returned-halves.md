# Refuse to exchange halves that one call returned from two vectors

When a function returns one half of each of two vectors as a pair, capture treated the pair as one loan, so `std::mem::swap(&mut x, &mut y)` on the halves, or storing one over the other through a reference, was accepted. The docs say such halves may not be exchanged. No false proof is known: every later use was already refused in the proof.

Capture now also compares which half each side holds, and refuses the exchange. Swapping elements of the two halves, and swapping two halves of the same split, is still accepted. Two kinds of correct code are now refused: exchanging the halves and never using them again, and passing both by `&mut` to a generic helper such as `h<T>(a: &mut T, b: &mut T)`.

Tests: three refused and two accepted cases in `charon_a_mutable_reference_cannot_exchange_the_loan_it_holds`, a nightly test. The gate, Clippy and docs check pass, and so do the 191 Rust import tests related to loans, slices and borrows. The full Rust import suite (626 tests) was not run to the end; 113 of its tests had passed when it was stopped, with no failures.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
