# A `break` that loses borrowed bytes is seen beside one that does not

One `break` writes the byte again and the other does not, so it may be lost.

```c filename=t.c
void take(int *p);
void lo(int *p, int c) {
    int i = 0;
    while (i < 3) {
        if (c > 0) { take(p); p[0] = 1; break; }
        if (c < 0) { take(p); break; }
        i = i + 1;
    }
}
```

```click
verifying "t.c";
extern void take(int32* p) {
    consumes uninitialized(p[0..1]);
    produces uninitialized((p + 0)[0..1]);
}
void lo(int32* p, int32 c) {
    owns uninitialized(p[0..1]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i; invariant i <= 3; decreases 3 - i; }
    step_until(function.exit);
    close();
}
```

```expect
fail: a call it made returned bytes of it unwritten that the function's caller may have written
```
