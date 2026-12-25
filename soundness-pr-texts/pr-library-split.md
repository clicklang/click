One gate test proved every standard-library theorem. It took 22 to 26 seconds against the gate's 30-second limit, and timed out once on a loaded machine.

Four tests now prove a quarter of the declarations each, and a fifth checks that the quarters cover every theorem exactly once. A sixth checks that every `IntRange` law's witness is a library theorem, which the single test did before. `verify_standard_library` still proves the whole library; it now calls `verify_standard_library_range`, which proves a range of theorems given the ones declared before it. The docs name the new tests.

In the gate the parts take 2.0, 3.9, 9.6 and 6.2 seconds. The full local gate passes. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
