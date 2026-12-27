# A view stated at a point serves an `apply` several steps later

`probe` needs its array viewable at the state its argument names. The proof
observes the range at `early`, and three later statements keep that fact.

```c filename=f.c
void f(int p[], int n) {
    int m = 0;
    p[0] = 1;
    m = n;
    p[0] = 2;
}
```

```click
verifying "f.c";
theorem probe(a: int32[], b: int32[], n: int32) {
    views b[0..n];
    ensures n == n by { close(); }
}
void f(int32 p[], int32 n) {
    owns p[0..n];
    requires 0 < n;
    ensures p[0] == 2;
} by {
    let early = statement(1).entry;
    step();
    step();
    observe(p[0..n]);
    step();
    step();
    step();
    apply(probe(p, at(early, p), n));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
