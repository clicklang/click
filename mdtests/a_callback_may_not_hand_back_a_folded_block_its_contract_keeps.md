# A callback may not hand back a folded block its contract keeps

The block is inside `cell(o)`, which `peek` returns and `Taker` does not.

```c filename=example.c
int32 peek(int32 *o) { return 0; }
```

```click
resource cell(o: int32*) {
    owns allocation(o, 4);
    owns o[0..1];
}

verifying "example.c";

contract int32 Taker(int32* o) { consumes cell(o); }
int32 peek(int32* o) { owns cell(o); }
theorem peek_is_taker() {
    ensures Taker(&peek) by { reveal(Taker(&peek)); close(); }
}
```

```expect
fail: the source contract leaves a resource that the target contract does not return
```
