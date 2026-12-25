Title: Fix crashes on conditional and `_Bool` operands

Four ordinary C shapes made Click stop with a panic or an internal error. None gave a false result.

```c
int f(unsigned a, long b, unsigned short c) { return (a ? 1 : 2) >> (b ? a : c); }  // with a and b or c known
long g(long a, long d, _Bool c, unsigned long w) { a = d ? (int)c : w; return a; }
int h(short a, unsigned b) { b *= (b == b); b = (b ? b : a) ? 1 : 2; return b; }     // with a and b known
int k(_Bool a, int b) { --a; return a << b; }
```

## Causes and fixes

1. `f` and `h`: an undefined-behavior check, or a test of a value, was left open by the first lookup, and adding the fact for one side then decided it. The code assumed that can't happen. It now keeps the sides that remain. If both sides contradict the facts it keeps both, or the undefined one, so it can only refuse more.
2. `g`: a 64-bit value is ordered by a key, and a cast of a 32-bit conditional or `_Bool` had none. It uses the key any stored word has. This also accepts `w = d ? c : a`, which was refused as a "type mismatch".
3. `k`: the value a reassigned `_Bool` parameter was passed had no written form, so the unproved goal could not be shown. It is now `at(function.entry, a)`, found through an index filled when the parameters are named. The proof of `k` needs two `have` lines, `a as int32 <= 1` and `0 <= a as int32`.

Design check
- Part: evaluation and raising (fast)
- Why this part: every step evaluates its operands, and every goal shown must raise
- Fast: one lookup by variable in the parameter index, and one key per 64-bit cast. No scan and no search. No scaling test was added
- Slow: none
- Fact-stable: the terms are unchanged. Facts decide which branches exist, as before. The audit finds nothing on the new tests
- Failure: `f` with too large a count is refused as "invalid shift"; `k` without its proof shows the goal

Size: 77 lines added and 50 removed in 6 source files, and 8 mdtests.

## Not fixed

- `long a; _Bool c; a = (unsigned long)c;` is still refused as a "type mismatch".
- "could not raise the generated statement safety obligation" remains for some shifts, such as `++b; a << b` with an `unsigned long b`.

## Testing

- Kernel tests 7,705 of 7,705, other library tests 3,706 of 3,706, mdtests, examples, 142 nightly mdtests about bytes, 13 linux-rbtree proofs, formatting: pass.
- 1,600 random C programs checked against clang and gcc: no false claim and no undefined program accepted. On 700 of them run on master too, internal errors went from 9 to 3, before the fix for `h`.
- Clippy: one error, `.err().expect()` in `src/surface/tests/expansion_tests.rs`, which is master's.
- Expansion, raise-lower and fact-stability audits: nothing failing on the 8 new mdtests.
- Not run: the full nightly suite, and those audits on the whole corpus.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
