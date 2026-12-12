# Deduce requires the entry fact even when the ambient scope supplies it

```c filename=initialization.c
void change(int *p, int *q) {
    *q = 1;
}
```

```click
verifying "initialization.c";
void change(int32* p, int32* q) {
    owns uninitialized(p[0..1]);
    owns *q;
    requires defined(*p);
    requires separate(memory(*p), memory(*q));
    ensures defined(*p);
} by {
    step();
    have separate(statement(0).footprint, memory(*p)) by {
        deduce(separate(memory(*p), memory(*q)));
    }
    have defined(*p) by {
        deduce(separate(statement(0).footprint, memory(*p)));
    }
    step();
    have defined(*p) by { close(); }
}
```

```expect
fail: could not prove the current goal from only its listed premises
```
