# Say where `outcomes` needs a throwing call

`outcomes { ... }` written one step before or after the call that may throw ended in an internal error:

```text
internal error: no checked proof driver accepts this proof script's shape
```

It is now an ordinary refusal that points at the tactic:

```text
`outcomes` requires a maybe-throwing call at the execution frontier
```

This is easy to hit, since one C++ `new` assignment takes several steps. No program changes between verified and refused. Only the message does.

Tests: one regression. `scripts/check.sh` and Clippy on all targets pass. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
