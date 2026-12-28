# A resource may claim that memory it holds is viewable

The claims lie inside ranges the body owns or views, so the memory cannot be
freed while the resource is folded. `keep` is lent the resource, and `run` can
still use the claims after the call.

```c filename=keep.c
void keep(int *p, int *q, int n) { }
void run(int *p, int *q, int n) { keep(p, q, n); }
```

```click
verifying "keep.c";

predicate live(p: int32*, n: int32) { viewable(p[0..n]) }

resource r(p: int32*, q: int32*, n: int32) {
    owns p[0..1];
    owns q[0..n];
    fact 1 <= n and n < 10;
    fact live(q, n);
    fact viewable(q[1..n]);
    fact viewable(memory(p[0..1]));
}

void keep(int32* p, int32* q, int32 n) {
    views r(p, q, n);
}

void run(int32* p, int32* q, int32 n) {
    owns r(p, q, n);
    ensures live(q, n);
    ensures viewable(q[1..n]);
} by {
    step();
    unfold(r(p, q, n));
    step_until(function.exit);
    fold(r(p, q, n));
    close();
}
```

```expect
pass
```
