# An opened resource left unwritten is not returned under another name

The one array `f` holds is inside `buffer(gg)` at its entry, and `e` is only
another name for it.

```c filename=an_opened_resource_left_.c
unsigned char gg[4];

void un(unsigned char *q);

int f(unsigned char *e, int i) {
    un(gg);
    return 0;
}
```

```click
verifying "an_opened_resource_left_.c";

extern void un(uint8* q) {
    consumes q[0..4];
    produces uninitialized(q[0..4]);
}

resource buffer(p: uint8*) {
    owns p[0..4];
}

int32 f(uint8* e, int32 i) {
    requires e + i == gg + i;
    requires 0 <= i;
    requires i <= 1;
    consumes buffer(gg);
    produces e[0..4];
    ensures 0 == 0;
} by {
    unfold(buffer(gg));
    step_until(function.exit);
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
