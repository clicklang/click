# Bring the Bitcoin read32 proof up to date with its library callees

Seven nightly `pinned_bitcoin_read32` tests have failed since #7973 with "has no body in this termination proof".

The proof's written-out `termination by` block had steps for three C++ library functions: `std::as_writable_bytes`, the `std::span` constructor and `std::span::operator[]`. Click sees these only through library contracts. Before #7973 every callee with a contract entered the termination proof as if it had a body, so expansion wrote steps for them. Now only functions with bodies do, and the steps are refused. They checked nothing, and `click expand` no longer writes them.

This removes the six steps from the proof and its expanded copy. In the expanded copy, two `requires` steps are also regenerated: Click now writes the range they name as `at(function.entry, memory(stream.data[0..4]))`.

Any saved proof with termination steps for an `extern` function is refused in the same way. Remove those steps or expand `program.termination` again.

## Tests

With the exporter, all 14 `pinned_bitcoin_read32` tests pass, including the one that regenerates the expanded copy and the one that replays it with no proof search. The seven failed on `master` before this change. The docs check passes. Only fixture files change, so the full gate was not run, nor was the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
