# Refuse a freed pointer used through an equal pointer

```text
Design check
- Part: fact store (equality graph) and symbolic execution (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: a use reads one entry keyed by the pointer's address-class root, one keyed by the
  class of the left operand of its additive spelling, and one keyed by its affine-class root.
  `free` files its block once; class merges carry the entries. No class or list of freed
  blocks is visited. Scaling test
  `a_freed_pointer_query_through_an_equality_ignores_its_class_and_other_frees`, at 16, 64
  and 256 aliases, equalities and freed blocks
- Slow: none
- Fact-stable: an equality can only refuse the use; it never changes the term
- Failure: `use of a pointer into a freed allocation: its value is indeterminate after the
  free`, naming the operation
```

## Problem

Click refused operating on a freed pointer only when the pointer was spelled in the freed
block. `int *r = id(p); free(p);` or `requires r == p` gave `r` another name, so using `r` was
accepted. With a later `malloc`, Click proved results that gcc at `-O1` and above does not give.

## Cost

Measured on straight-line programs with 4, 8 and 12 freed blocks: +18 work units for each
pointer comparison after a free and +4 for each statement, the same at every size.

## Still accepted

- `b->p` read after `free(p)` under `requires b->p == p`. The read is a new value nothing ties
  to the one before the free. **This still gives a wrong result with gcc** and needs its own fix.
- A pointer returned by a call whose contract does not say which block it points into.
- The one-past-the-end pointer of a freed block, because a live block can start there.

Pointers to ended locals under another name are not covered.

## One correct shape is newly refused

A pointer `r` equals `p`, one arm of an `if` frees `p`, and the proof joins the arms with
`branch ensuring`. Later the C tests which arm ran and uses `r` only where nothing was freed.
That use is now refused, because the join records a block freed in either arm as freed.
Master already refuses the same use of `p`. No checked-in example compared has this shape.

Way round, with no change to the C: do not join the arms. Leave the proof out, or split it on
the condition (`by { if error == 0 { ... } else { ... } }`). Both were checked and verify.

## Changed message

`returned_allocation_free_invalidates_returned_alias.md` stores through `q[0]` after `free(q)`.
It is still refused, now at the pointer arithmetic, as master already does when `q` is the
allocation's own name. A new twin with `*q` keeps the invalid-access check covered.

## Checked

- `scripts/check.sh` with Charon: passes (11,153 unit tests, the mdtests, `examples/`).
- Clippy on all targets: clean.
- Fact-stability and raise-lower audits on the 525 mdtests that use `free` or `realloc`: no
  fact-stability failure. Raise-lower lists 8 differences in 4 files; master lists the same 8.
- Verdicts on 507 of those mdtests, nightly ones included, before and after: only the new
  rejection tests differ. This compared an earlier build of the patch, on an earlier base.
- Not run: the nightly suite, the whole-repository audits, and cJSON and json-c.
