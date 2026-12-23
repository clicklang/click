# A callback may not hand back a block its contract sometimes keeps

`Keeper` returns the block only when `n > 0`. `peek` always returns it, so
where `n <= 0` nobody would own it.

```c filename=example.c
int32 peek(int32 n, int32 *o) { return n; }
```

```click
verifying "example.c";

contract int32 Keeper(int32 n, int32* o) {
    consumes allocation(o, 4);
    if n > 0 {
        produces allocation(o, 4);
    }
}
int32 peek(int32 n, int32* o) { owns allocation(o, 4); }
theorem peek_is_keeper() {
    ensures Keeper(&peek) by { reveal(Keeper(&peek)); close(); }
}
```

```expect
fail: contract-refinement proof does not establish `Keeper(&peek)`
```
