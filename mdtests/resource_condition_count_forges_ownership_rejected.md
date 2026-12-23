# A stale count in a resource condition cannot forge ownership

`forge` has no permission on `*q`. If `late` could be folded while the count
is 0 and unfolded once it is 1, `forge` would own `*q`, its caller would keep
`x == 1`, and Click would prove `run() == 1`. The compiled program returns 5.

```c filename=forge.c
void forge(int *p, int *q) { *q = 5; }
int run(void) { int a = 0; int x = 1; forge(&a, &x); return x; }
```

```click
authorized resource item(p: int32*) {}
resource late(p: int32*, q: int32*) {
    if count(item(p)) == 1 { owns *q; }
}

verifying "forge.c";

void forge(int32 *p, int32 *q) {
    requires count(item(p)) == 0;
    owns authority(item(p));
    produces item(p);
} by {
    fold(late(p, q));
    create(item(p));
    unfold(late(p, q));
    step();
    step_until(function.exit);
    close();
}

int32 run() { ensures result == 1; } by {
    step(); step(); step(); step();
    create(authority(item(&a)));
    step();
    destroy(item(&a));
    destroy(authority(item(&a)));
    step_until(function.exit);
    close();
}
```

```expect
fail: resource `late` condition reads `count(item(p))`, but its body does not own the authority for that population
```
