This function passes an array that sits inside a struct inside a returned struct:

```c
struct pair { int left[2]; int right[2]; };
struct triple { int tag; struct pair inner; };
int f(void) { return *same(make_triple(3).inner.right) * 10; }
```

`click verify` accepts its proof, but the proof `click expand` writes for it was refused.

**Cause.** The expanded proof has to name that array. #7900 taught expansion to name an array that is a direct member of a returned struct. For one inside a nested struct it still printed a byte offset from the start of the record. That form doesn't say how long the array is, so Click couldn't show that the read stays inside it.

**Fix.** Follow the nested structs down to the array and print its full path, `returned_record->inner.right`. Each step looks the nested struct up by offset in the existing field index, so the work grows with the nesting depth and not with the number of fields.

**Not covered.** An array reached through an array of structs, such as `make(3).arr[1].right`, still doesn't expand to a proof that verifies.

**Test.** One gate test expands and rechecks arrays one and two structs deep, and checks that each of two neighbouring arrays prints under its own name.

Design check
- Part: raising a kernel address to Surface syntax, for expansion (slow)
- Why this part: only the printed proof was wrong; verification already accepted the original
- Fast: none
- Slow: one indexed field lookup per nesting level, counted as deterministic work; expansion writes the member path, which is existing syntax
- Fact-stable: no change to lowering
- Failure: unchanged

Checks: `scripts/check.sh`, Clippy and the full expansion audit (32,985 sites, 0 failures) passed on 6a6963cc93, before the last merge from master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
