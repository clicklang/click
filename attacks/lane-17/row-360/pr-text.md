Title: Withdraw what an opened resource published until its scope closes

`click verify` could accept a read of freed memory, or a false result, inside a `with` scope. While `with(r) { ... }` is open, `r` stays listed in the state beside its open body. It also kept what it had published before the scope opened, even after a call took the body away.

Design check
- Part: resource facts and checked execution (fast).
- Why this part: opening and closing a scope decide which reads the state permits, and every read depends on that.
- Fast: one indexed lookup of the opened resource's owner, then that owner's own published views. No other resource is visited. Scaling test: `moving_a_members_read_authority_ignores_unrelated_owners` in `src/scaling_tests/kernel/population_access/tests.rs`, at 8, 32, 128 and 512 unrelated owners. `observe` on a resource whose body is not held also asks once per open scope.
- Slow: no new search.
- Fact-stable: no change to lowering. Both audits list the same failures with and without this change.
- Failure: the existing "missing resource fact `views ...`", and for `observe`: "the observed resource is open and its body is not held here; observe it after its scope closes".

## What was accepted

**1. A read of freed memory.** Every body below is verified; only `malloc` and `free` are assumed.

```c
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a; drop(s); a = *s; spin(s); return a; }
```

With `resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }`, the calls and the read were accepted inside `with (guarded(s))`. `drop` takes the body and frees it, but the view `guarded(s)` had published still permitted `a = *s`. `spin` never returns, so it can claim to give the body back.

**2. A false result.** With `resource one(p: int32*) { owns *p; fact *p == 1; }`, inside `with (one(s))`:

```c
void hide(int *p) { }
void two(int *p) { *p = 2; }
void back(int *p) { *p = 1; }
int f(int *s) { int a; hide(s); two(s); a = *s; back(s); return a; }
```

`hide` takes `*s` and `two` sets it to 2. `observe(one(s))` after that stated `*s == 1` again, so `f` was proved to return 1. It returns 2.

The same holes were open through an equal name for the resource, and through a resource nested in another one and observed first.

## The fix

- Opening a resource withdraws everything it had published. Inside the scope, reads go through the body.
- Closing the scope publishes views of the memory its body owns again.
- `observe` on an open resource is refused when something its body owns is no longer held. A resource whose body is still held, or that owns nothing, can be observed as before.

`observe`'s reference section states the new rule.

## Known limits

Inside its own scope, a resource can no longer be observed after a call took part of its body. The repair is to observe it before the scope opens or after it closes. No checked-in proof is affected.

## Testing

Eight new mdtests, four must-fail and four must-verify, and one scaling test.

- Unit tests with the gate feature: 11,199 pass, with Charon and the C++ exporter present. All mdtests and examples pass. Clippy is clean.
- 20 false programs that master accepts are all refused, and 16 true ones still verify.
- Of 5,021 generated programs, 18 change, all true ones that master refused: a write to an array element inside a `with` kept the scope from closing ("missing resource fact `owns ...`"), because a view the opening had left behind blocked it. The view is now withdrawn. The 1,766 attack programs do not change.
- Nightly tests were not run.

This applies on top of the row 313 series and needs it.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
