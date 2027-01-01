# Say that a joined pointer to a local needs the GCC option on return

Documentation only; no verifier change.

GCC may return null for a pointer that addresses one of the function's own locals, from `-O2` and at `-Os`. Click treats `return &x;` as unknown, but a pointer that only may be such an address keeps its value where the proof joined the arms of an `if`, `?:`, `switch` or `goto`, or after a loop, also when it is then read back from a cell or returned by a call. What Click proves about it holds for a GCC build only with `-fno-isolate-erroneous-paths-dereference`, as `trust.md` already says in general. The `return` paragraph of `undefined-behavior.md` now says so and links to the option.

The example in `capture.md` (`return same(&x)` with `ensures result == p`) is one Click now refuses. It is replaced by a joined pointer, which Click accepts and for which GCC 13.3 returns null at `-O2` and `-Os`, and not with the option.

Ran `scripts/check.sh --docs-only`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
