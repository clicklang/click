# Restore a resource under an equal pointer's name

```text
Design check
- Part: the equality graph's pointer facts, and closing a `with` scope (fast)
- Why this part: a coverage fact is found by class on every access, and every close names its member
- Fast: coverage facts are keyed by the pointer's bounds class, one lookup; a close compares the written name with the innermost open scope only. Scaling tests: coverage_through_an_equal_pointer_ignores_aliases_of_the_address and a_close_names_the_innermost_member_beside_any_outer_scopes
- Slow: none
- Fact-stable: a close already lowered the written name; when it is known equal, the held name replaces it after lowering, and no term is lowered differently
- Failure: unchanged
```

A box that points to another box could not be used through a second name for the inner pointer. With `p == *h` known:

- An access through `p` was refused although `*h` was known to cover it. Coverage facts were filed under the address of the pointer's bounds owner, and a pointer equality joins the bounds, not those addresses. They are now filed under the bounds.
- `with (buf(p))`, opened on a held `buf(*h)`, refused to close with "population restoration scopes must close in order". The scope is opened under the held name but closed under the written one. The close now takes the name of the innermost open scope when the two are known equal.

An equal address is still not enough for either: `address(p) == address(q)` says nothing about bounds.

After a store through `p`, a proof still has to say `have *h == p by close();` before the inner scope ends.

Tests: three mdtests (one accepted, two refused), a unit test for both orders of the facts, and two scaling tests.

`scripts/check.sh` and Clippy pass on this commit. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
