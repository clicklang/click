# Refuse a pointer read before a call that may replace a block named by a witness

A resource can name its block by a hidden pointer, a witness:

```click
resource st(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}
```

A call that borrows `st(b)` may free that block and put another in its place. The old pointer was still usable afterwards:

```c
int *x = b->p;
op(b);      // may free the block and store a new one
return *x;  // accepted, although it may read freed memory
```

#8240 and #8265 refuse this for blocks named without a witness. The blocks named by a witness were left out. They now follow the same rule, at the same places: calls, loops and joined workers. The witness is read from its fact (`b->p == q`, also with a constant offset).

What to do when a program is refused: read the pointer again after the call. If the call keeps the pointer, say so in its contract: `ensures b->p == old(b->p);`.

Correct programs lost: one form. A resource that owns its allocation at an offset from the witness, `owns allocation(q - 1, 8);` with `b->p == q - 1`, cannot be used after a call that borrows it. Write `owns allocation(b->p, 8);`. No program in the repository has this form.

Still accepted, and now documented: a witness that is stated only inside an `or` or through a cast.

## Design check

- Part: calls, loops and joined workers (fast)
- Why this part: every call changes which blocks may be freed; there is no search
- Fast: the facts and clauses of the resources that are lent, each fact read once; each witness is looked up by name. Where one witness is read through another, the clauses not yet read are tried again once per link of that chain; the scaling test does not cover this. Scaling test `a_call_that_borrows_witness_blocks_costs_what_it_borrows`: 2, 4, 8 and 16 blocks named by witnesses, and as many kept outside the call
- Slow: none
- Fact-stable: lowering is not touched
- Failure: "use of a pointer into a freed allocation", or "invalid memory access" for a read through the pointer. The lost form gives the first message, at the function's end, at a second call or at an `unfold`. At the function's end this error was reported as an internal error; it is now a tactic error, and `diagnostic_tests` checks that

Tested on master cd7b306a7a: Clippy, the gate, this PR's scaling test, the `design/` proofs, and the fact-stability and raise-lower audits. Of 1,021 programs and repository files with a `where` clause, 16 are newly refused (8 different ones, each stored twice); all are test programs that use a pointer the call may have freed. The raise-lower audit has 5 new entries, all in the two new mdtests with an offset; master has the same gap on those files. Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
