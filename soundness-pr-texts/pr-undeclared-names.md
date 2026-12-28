# Refuse undeclared names in resource parameter types and predicates

## What was wrong

#8119 refuses a name that a resource's body doesn't declare. Two other declarations still accepted one:

```click
resource r(p: int32*, t: cell(tmp)) { field w: int32; }
predicate above(x: int32) { x > n }
```

Neither is a known soundness hole. Since #8119 the kernel refuses `t: cell(tmp)` when the resource is used, and a predicate's undeclared name was refused when the predicate was used. The error came late, though, away from the mistake, and a declaration that nothing used was never reported.

## The fix

- **Resource parameters:** a resource parameter's type may name the ordinary parameters, and program functions by address. Any other name is refused at the declaration: "unknown name `tmp` in `t: cell(tmp)` (resource `r` parameter)".
- **Predicates:** a predicate body may name its parameters, its own binders, and program functions by address. Any other name gets the message Click already gives for a predicate or pure function that reads a C global, now shared by all of these checks.

```
Design check
- Part: declaration validation (fast)
- Why this part: a wrong declaration is refused once, before any proof reads it
- Fast: walks only the declaration as written, with set and map lookups per name; no facts or states are read, so there is no new scaling test
- Slow: not touched
- Fact-stable: no facts are read
- Failure: unknown name `tmp` in `t: cell(tmp)` (resource `r` parameter)
```

## Compatibility

Every existing mdtest, and all 422 files in `examples/` and `design/`, gave the same output with this change as without it, compared on the commit #8119 merged. A predicate or a resource parameter's type with an undeclared name that nothing uses was accepted before and is now refused.

## Tests

- A unit test with an undeclared name in a resource parameter's type and in two predicates, and three accepted declarations, one naming a program function by address.
- `cpp_a_named_childs_undeclared_argument_is_refused.md`: the C++ twin of the regression in #8119. Its locked import is checked in with it.

`scripts/check.sh` and Clippy passed before the latest merge with master. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
