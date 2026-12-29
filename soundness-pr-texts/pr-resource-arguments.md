# Convert a resource's integer arguments as a predicate's are

The reference says an integer literal takes the type its position expects, and that an integer converts implicitly where the target type holds its every value. Predicates did that. Resources didn't:

```c
abstract resource slot(k: int64);
int32 f(int32 i) { owns slot(0); owns slot(i); }   /* both ended in "internal error" */
```

Now `slot(0)` is `slot(0i64)` and `slot(i)` is `slot(i as int64)`, in contracts, `fold`, `unfold`, `contains`, loop clauses and the bodies of other resources.

## What it costs

**Correct programs newly refused:** none found. No mdtest or example changes verdict (8,093 files). Nor does any proof in `design/` that verifies on its own (164 files), nor the Rust Adler-32 project there, assembled by its script.

**Newly refused, and wrong before:** a literal the parameter's type doesn't hold. For `size(k: uint64)`, master read `size(-18446744073709551615)` as `size(1)`.

An `int32` passed for a `uint32` still has to be written `i as uint32`. It was an internal error; the message now says that.

## What was checked

Generated programs, compared with master:

| | wrong, still refused | correct, newly accepted | correct, refused by both |
|---|---|---|---|
| Literals of every integer type | 399, and one more that master accepted | 60 | 0 |
| All 56 pairs of integer types, in contracts, folds and loops | 498 | 151 | 44 |

The 44 are refused on master too. 26 ask for `slot(3)` where only `v == 3` is known, which a written cast doesn't prove either. 18 use a proof step that isn't allowed in that place.

Six C++ programs (two correct, four wrong) give the same results. Expanding six proofs that use such arguments gives proofs that verify.

## Which were not tried

New Rust programs (the captured Rust proofs in the repo verify as before), and `float` parameters. A constructor or `fold` field's value (`{ s: i }`) is unchanged: it must already have the field's type.

## Design check

- Part: argument lowering for resources (fast).
- Why this part: every written resource needs its arguments at their declared types.
- Fast: reads one argument's value and its parameter's type, and no collection, so there is nothing to scale with and no new scaling test.
- Slow: nothing. An expanded proof writes `slot(i)` or `slot(i as int64)`; both lower to the same resource.
- Fact-stable: the conversion reads only the two types, never a fact. The fact-stability audit gives the same counts as master.
- Failure: "resource `word` argument 0 expects uint32, got int32 ...; a conversion that can change the value is written, as in `(uint32) ...`" and "resource `size` argument 0: `-18446744073709551615` is not a value of uint64".

## Testing

`scripts/check.sh` passes, without the Rust (Charon) suite: Charon isn't installed where this ran, and the run took longer than ten minutes. Clippy passes. All 3,138 scaling tests pass, including the nightly ones. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
