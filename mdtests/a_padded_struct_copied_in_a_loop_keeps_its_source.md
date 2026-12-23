# A padded struct copied in a loop keeps its source

The copy may leave any value in the target's padding, but the padding stays
initialized, and nothing about the separately owned source changes.

```c filename=loop.c
struct padded { char tag; int value; };
struct holder { int head; struct padded inner; };
int copy(struct holder *to, struct padded *from) {
    int i;
    for (i = 0; i < 2; i++) {
        to->inner = *from;
    }
    return from->value;
}
```

```click
verifying "loop.c";
int32 copy(struct holder* to, struct padded* from) {
    owns *to;
    owns *from;
    ensures result == old(from->value);
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i;
        invariant i <= 2;
        invariant from->value == old(from->value);
    }
}
```

```expect
pass
```
