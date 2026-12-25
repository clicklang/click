# A loop may not keep a unit it spends under an equal name

`r(a)` and `r(b)` are two units of one resource where `a == b`.

```c filename=a_loop_may_not_keep_a_unit_it_spends_equal_names.c
void get(int k);
void eat(int k);
void f(int n, int a, int b) {
    get(a);
    get(b);
    while (n > 0) {
        eat(a);
        n = n - 1;
    }
}
```

```click
verifying "a_loop_may_not_keep_a_unit_it_spends_equal_names.c";
abstract resource r(k: int32);
extern void get(int32 k) { produces r(k); }
extern void eat(int32 k) { consumes r(k); }
void f(int32 n, int32 a, int32 b) {
    requires n >= 0;
    requires a == b;
    produces r(a);
    produces r(b);
} by {
    step_until(loop(0).entry);
    loop { invariant n >= 0; decreases n; }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
