# Restore a resource under an equal pointer's name

```text
Design check
- Part: the equality graph's coverage lookup, and closing a `with` scope (fast)
- Why this part: forming a pointer asks for coverage on every step, and every close names its member
- Fast: a second index of coverage facts, keyed by bounds class, block and place; one lookup gives at most eight candidates. A close compares the written name with the innermost open scope only. Scaling tests: coverage_of_equal_pointers_is_selected_by_place (4, 16 and 64 facts; every shape and 256 in nightly), coverage_through_an_equal_pointer_ignores_aliases_of_the_address, a_close_names_the_innermost_member_beside_any_outer_scopes
- Slow: none
- Fact-stable: a close already lowered the written name; when it is known equal, the held name replaces it after lowering, and no term is lowered differently
- Failure: unchanged
```

A box that points to another box could not be used through a second name for the inner pointer. With `p == *h` known:

- An access through `p` was refused although `*h` was known to cover it. Coverage facts are filed under the address of the pointer's bounds owner, and a pointer equality joins the bounds, not those addresses. That lookup is unchanged and still comes first. When it finds nothing, a new index finds the facts of equal pointers by where their ranges lie. A query registers its terms first, and the lookup then only reads.
- `with (buf(p))`, opened on a held `buf(*h)`, refused to close with "population restoration scopes must close in order". The scope is opened under the held name but closed under the written one. The close now takes the name of the innermost open scope when the two are known equal.

An equal address is still not enough for either: `address(p) == address(q)` says nothing about bounds.

Limits:

- Among several ranges of symbolic length under equal pointers, the index picks the nearest start, which may not be the one that covers. Stating the coverage under the used name still works.
- After a store through `p`, a proof still has to say `have *h == p by close();` before the inner scope ends.

Cost: between 1.6% fewer and 2.7% more instructions on nine examples, in a debug build, measured before two later merges with master.

Tests: three mdtests (one accepted, two refused); unit tests for both orders of the facts, for symbolic indices, and against an independent model over random equalities, ranges and forks; three scaling tests in the gate and a larger one in the nightly suite, which was run by name.

`scripts/check.sh` and Clippy passed before the latest merge with master. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
