Title: Stand at an `if` or loop that begins a C++ `try`

When a C++ `try` began with an `if` or a loop, a proof could not work on that statement: `branch` and `loop` refused, and `step` ran the whole `if` at once or failed when its condition was undecided. The same statement in second position worked.

`step`, `branch`, `loop` and the implicit proof now enter the `try` first, so its first statement is treated like any other.

**This changes step counts.** A proof that counts steps over a decided `if` at the start of a `try` needs more of them, the same number as for that `if` in second position:

```cpp
int r = 0;
try {
    if (r == 0) { r = 1; r = 2; }
    r = 3;
}
```

To reach the point where `r == 2`:

- before: `step(); step();`, where the second step ran the whole `if`
- after: `step(); step(); step(); step();`, which are the declaration, the `if` and its two assignments

No proof in this repository needs editing: every existing C++ mdtest gives the same output before and after. Proofs outside it may. A step inside such an `if` can now be named and split, which was not possible before.

Design check
- Part: stepping and branching over the program (fast)
- Why this part: every proof of such a `try` passes this point, and nothing is searched
- Fast: reads the source layout by statement index, once per nested `try` that begins at the current statement; entering one records its handler as before. No scaling test added
- Slow: the implicit proof splits at the `if` as it does elsewhere; expansion writes `branch`
- Fact-stable: no lowering changes, and no fact is read
- Failure: the refusals `branch`, `step` and `loop` already give

Tested: all 11,121 unit tests passed in the gate. Its mdtest run failed only on one new test here, which expected the wrong error text; with the text corrected, both new tests pass, and the gate was not rerun after that. Not run: nightly tests, Bitcoin, the C++ projects.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
