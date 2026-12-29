# A loop returns each unit it spends

Each pass spends one of two equal units and gets another, so it ends with the
two its head holds.

```c filename=a_loop_returns_each_unit_it_spends.c
void get(int k);
void eat(int k);
int f(int n, int k) {
    get(k);
    get(k);
    while (n > 0) {
        eat(k);
        get(k);
        n = n - 1;
    }
    return 0;
}
```

```click
verifying "a_loop_returns_each_unit_it_spends.c";
abstract resource t(q: int32*);
resource r(k: int32) { let q: int32* where 0 == 0; owns t(q); }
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
