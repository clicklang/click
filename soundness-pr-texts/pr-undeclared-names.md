Title: Refuse a resource body's undeclared names where they are declared

## What was wrong

A resource body could name a variable its declaration does not bind:

```click
resource r(p: int32*) { field w: int32; owns *p; owns c: cell(tmp); fact c.v == w; }
```

Inside a C, C++ or Rust loop, opening a resource with fields read `tmp` from the function doing the opening. Two functions holding `r(p)` could therefore mean different cells by it, and a caller could prove that memory its callee had written was unchanged. Click verified such a program with `ensures result == 5`; compiled and run, it returns 1. A named child's argument, an unnamed child's argument, a memory range and a token's argument all behaved this way. In one form, unfolding panicked instead ("memory element width must be positive").

## The fix

- **At the declaration:** a body may name its parameters, its fields, its witnesses, a match arm's constructor bindings, a clause's own binder, and program functions by address (`fact SetsZero(&f)`). Any other name gets the unknown-name error that contracts give, located at the resource's declaration. The check covers memory, children, tokens, allocations, quantities, guards, facts, field equations, witness conditions, match arms, iterated ownership and abstract resources.
- **In the kernel:** every resource body now opens in its own scope, as matched bodies already did. The name check alone is not enough, because a program function may share its name with a caller's variable.

```
Design check
- Part: declaration validation (fast), and the scope a resource body is evaluated in (fast)
- Why this part: a wrong declaration is refused once, before any proof reads it
- Fast: walks only the body as written, with set lookups in the declaration's own names and map lookups for function names; the kernel change starts from an empty scope and adds no reads or scans, so there is no new scaling test
- Slow: not touched
- Fact-stable: no facts are read
- Failure: unknown name `tmp` in `c: cell(tmp)` (resource `r` body)
```

## Compatibility

Every existing mdtest, and all 422 files in `examples/` and `design/`, give the same output as before.

**One use that was correct stops verifying.** A body may no longer name a global array. Before, this worked in one case: a named child's argument (`owns c: cell(ga)`), opened and folded only inside loops, in functions that read the array. Functions that wrote it through the resource were already refused, and so was opening it outside a loop. The replacement is to declare a parameter and pass the array: `resource r(p: int32*, a: int32*)`, held as `r(p, ga)`. Resolving the global by name instead could reopen the leak, because a `static` array in another file or inside a function may have the same name and a different address. No checked-in file uses this.

## Tests

- `a_named_childs_undeclared_argument_is_refused.md`, whose declaration was accepted before, and `a_named_childs_argument_is_a_declared_parameter.md`, a function using the same resource with the parameter declared.
- `a_resource_parameter_shadows_a_local_in_a_loop.md`: the resource and the function have different `tmp` and `n`, through unfold and fold in a loop.
- A unit test with 23 refused bodies, one or more for each position, and 6 accepted ones.
- A kernel unit test that a body does not see the locals of the function opening it.

`scripts/check.sh` passes. Clippy passes apart from one warning already on `master` (`let_and_return` in `src/kernel/tests/resource_tests.rs`). The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
