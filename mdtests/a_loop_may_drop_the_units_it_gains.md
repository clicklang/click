# A loop may drop the units it gains

Each pass gains a unit. A function may drop a token anywhere, so the pass still
reaches the loop head.

```c filename=a_loop_may_drop_the_units_it_gains.c
void get(int k);
void eat(int k);
int f(int n, int k) {
    get(k);
    get(k);
    while (n > 0) {
        get(k);
        n = n - 1;
    }
    return 0;
}
```

```click
verifying "a_loop_may_drop_the_units_it_gains.c";
abstract resource t(k: int32);
resource r(k: int32) { owns t(k); }
extern void get(int32 k) { produces r(k); }
extern void eat(int32 k) { consumes r(k); }
int32 f(int32 n, int32 k) {
    requires n >= 0;
    produces r(k);
    produces r(k);
} by {
    step_until(loop(0).entry);
    loop { invariant n >= 0; decreases n; }
    step();
    close();
}
```

```expect
pass
```
