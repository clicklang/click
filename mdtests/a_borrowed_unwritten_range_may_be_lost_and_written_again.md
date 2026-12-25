# A borrowed unwritten range may be lost and written again

A byte a call hands back unwritten is written again before the return, on every
path that lost it. Bytes the function never wrote stay as its caller left them.

```c filename=t.c
void take(unsigned char *a);
void rewrite(unsigned char *a) { a[0] = 1; take(a); a[0] = 2; }
void untouched(unsigned char *a) { }
void one_arm(unsigned char *a, int c) {
    if (c) { a[0] = 1; take(a); a[0] = 2; }
}
void after_join(unsigned char *a, int c) {
    a[0] = 1;
    if (c) { take(a); }
    a[0] = 2;
}
void each_pass(unsigned char *a) {
    int j = 0;
    while (j < 2) { a[0] = 1; take(a); a[0] = 2; j = j + 1; }
}
void after_break(unsigned char *a, int c) {
    int j = 0;
    while (j < 2) {
        if (c) { a[0] = 1; take(a); break; }
        j = j + 1;
    }
    a[0] = 2;
}
int f(unsigned char *a) {
    a[3] = 7;
    rewrite(a);
    untouched(a);
    one_arm(a, 1);
    after_join(a, 1);
    each_pass(a);
    after_break(a, 1);
    return a[3];
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void rewrite(uint8* a) {
    owns uninitialized(a[0..4]);
}
void untouched(uint8* a) {
    owns uninitialized(a[0..4]);
}
void one_arm(uint8* a, int32 c) {
    owns uninitialized(a[0..4]);
}
void after_join(uint8* a, int32 c) {
    owns uninitialized(a[0..4]);
}
void each_pass(uint8* a) {
    owns uninitialized(a[0..4]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= j; invariant j <= 2; decreases 2 - j; }
    step_until(function.exit);
    close();
}
void after_break(uint8* a, int32 c) {
    owns uninitialized(a[0..4]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= j; invariant j <= 2; decreases 2 - j; }
    step_until(function.exit);
    close();
}
int32 f(uint8* a) {
    owns a[0..4];
}
```

```expect
pass
```
