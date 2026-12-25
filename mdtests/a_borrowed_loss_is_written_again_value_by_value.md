# A borrowed loss is written again value by value

Each store writes one `int` of what the call lost. The rest of the borrowed
range was never written and may stay so, also where its length is a parameter.
A pass that writes the loss again before a `break` leaves nothing lost, though
the other exit never wrote.

```c filename=t.c
void take(int *p);
void take_n(int *p, int n);
void part(int *p) { take(p); p[0] = 1; p[1] = 1; }
void bounded(int *p, int n) { take_n(p, n); p[0] = 1; p[1] = 1; }
void before_break(int *p, int c) {
    int i = 0;
    while (i < 3) {
        if (c > 0) { take(p); p[0] = 1; p[1] = 1; break; }
        i = i + 1;
    }
}
```

```click
verifying "t.c";
extern void take(int32* p) {
    consumes uninitialized(p[0..2]);
    produces uninitialized((p + 0)[0..2]);
}
extern void take_n(int32* p, int32 n) {
    consumes uninitialized(p[0..n]);
    produces uninitialized((p + 0)[0..n]);
}
void part(int32* p) {
    owns uninitialized(p[0..4]);
}
void bounded(int32* p, int32 n) {
    requires n == 2;
    owns uninitialized(p[0..n]);
}
void before_break(int32* p, int32 c) {
    owns uninitialized(p[0..4]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i; invariant i <= 3; decreases 3 - i; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
