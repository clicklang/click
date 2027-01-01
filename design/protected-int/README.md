# Spinlock protecting an integer

Run `click verify design/protected-int/guard.click` from the repository
root. The [C code](guard.c) acquires a flag with C11 atomic exchange,
writes an ordinary integer and releases the flag. The [Click proof](guard.click)
uses an ordinary resource for the integer.

```click
resource payload(data: int32*) {
    owns *data;
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}
```

`run` starts with any initialized integer and folds it into
a payload. `init` consumes the atomic cell and the payload and sets the
bit to one. Each attempt in `lock` exchanges zero for the bit and takes
as many payloads as the old value. Zero gives the caller no payload
and the loop retries. One ends the loop with one payload.

`set` unfolds that payload to recover ownership of the integer.
After writing 42 it folds the payload again. `unlock` consumes it to restore the bit to one.
Each acquisition can observe a fresh value satisfying the invariant.

The shared invariant has one opaque atomic child. The payload's arguments
determine its initialized memory ranges. The example uses the bundled
`atomic_exchange` contract with the default C11 ordering. Acquisition
may diverge. The proof makes no fairness or progress guarantee.

The [nonnegative variant](../../mdtests/shared_counted_payload.md) adds
`fact *data >= 0;` to the payload. It starts with a nonnegative integer,
recovers the bound on acquisition and proves it again after the write.
The [range example](../../mdtests/shared_protected_integer.md)
expresses ownership directly as an integer prefix.

The [two-worker counter](../../examples/shared-counter/README.md) uses
the same lock with an unsigned payload. It splits a single loan across
two pthread workers and rejoins their shares in the parent.
