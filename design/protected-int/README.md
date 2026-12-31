# Spinlock protecting an integer

Run `click verify design/protected-int/guard.click` from the repository
root. The [C code](guard.c) uses C11 atomic exchange to acquire a flag, then
writes an ordinary integer and releases the flag. The [Click proof](guard.click)
treats both as parts of one shared resource.

```click
resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns data[0..c.value];
}
```

When the bit is one, the invariant holds the integer. When it is zero,
the range is empty and the successful acquirer holds the integer.
`init` takes the atomic cell and the integer before the resource is
published. `lock` returns the integer, `unlock` consumes it, and `set`
writes 42 only between those calls. `run` verifies the entire sequence.

A shared opening samples the atomic child again. It can expose the
integer only when no conflicting owner remains in the caller. A second
acquire while still holding the integer is refused. The sampled memory
value is forgotten at an opening, so an old value cannot justify a
claim after reacquisition. A folded shared input gives no direct read
access to the protected integer. Ordinary separation checks reject an
alias between the atomic flag and the protected integer.

The resource has a deliberately narrow shape. It has one opaque atomic
child, and at most one initialized `int32` prefix whose length is that
child's sampled field. This example does not establish a general rule
for arbitrary memory inside shared invariants. Calls still use the
bundled `atomic_exchange` contract and its default C11 ordering.
`lock` and `run` permit divergence. The proof does not establish
fairness or progress.

The [fixture](../../mdtests/shared_protected_integer.md) verifies the
successful transfer. Separate fixtures reject an unguarded write,
an alias, a duplicate acquire, a write after release, and an old-value
claim after reacquisition.
