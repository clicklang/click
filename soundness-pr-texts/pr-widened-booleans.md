Title: Convert a boolean cast to unsigned long on to long, and show narrowed wide sums

Two ordinary C shapes were refused with a message about Click itself instead of the program. Neither gave a false result. The pull request that fixes crashes on conditional and `_Bool` operands lists both as not fixed; the two are independent.

```c
long g(_Bool c) { return (unsigned long)c; }             // refused: "a value that does not match its declared type"
int f(int a, unsigned long b) { return a << (b + 1); }   // could not raise the generated statement safety obligation
```

1. `g`: a `_Bool` converted to `unsigned long` had no conversion on to `long`. 0 and 1 are the same in both types, so the value is now read from the boolean directly.
2. `f`: the shift count is the low 32 bits of `b + 1`. When the proof doesn't show the count is in range, the goal has to be printed, and that form had no way to be written. It is now `((b + 1u64) as uint32)`, and the same for `b - 1`. It reads back as the same term.

Design check
- Part: evaluation of casts, and raising (fast)
- Why this part: every step evaluates its operands, and every goal shown must raise
- Fast: a match on the term's own form in both. No index, scan or search, so no scaling test was added
- Slow: none
- Fact-stable: no fact is read
- Failure: a shift that the proof does not cover now shows the unproved goal, with the count written out

Size: 62 lines added in 2 source files, and 4 mdtests: a boolean that must convert, a false claim about one, and the two goals.

## Testing

On this branch merged with master 0d2d2100b2:

- Kernel tests 7,720 of 7,720, mdtests, examples, formatting: pass.
- Library tests: 2,918 of 2,923 passed in the full run, on a heavily loaded machine. The other five hit the 30-second limit, and each passes when run alone, in 13 to 22 seconds.
- Expansion, raise-lower and fact-stability audits: nothing failing on the 4 new mdtests.
- Not run: `scripts/check.sh` as a whole, and Clippy.
- Not run: the full nightly suite, and the audits on the whole corpus.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2u7KCEWR7Hrig1V4
