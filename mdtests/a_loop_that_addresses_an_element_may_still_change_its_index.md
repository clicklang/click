# A loop that addresses an element may still change its index

The loop takes `&a[k]`, which only reads `k`, and also hands `&k` to a call that
changes `k`, so `k` is not what it was.

```c filename=t.c
void set(int *p, int v) { *p = v; }
int f(int *a) { int i; int k = 0; for (i = 0; i < 2; i++) { set(&k, 1); int *p = &a[k]; } return k; }
```

```click
verifying "t.c";
void set(int32* p, int32 v) { owns p[0..1]; ensures p[0] == v; }
int32 f(int32* a) {
    owns a[0..2];
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 0` failed
```
