# A labelled call beside a read that it leaves alone is accepted

The label stays on a statement of its own, before the check of the call.

```c filename=order.c
static int x = 1;
static int same(void) { return 1; }
int f(void) {
    x = 1;
    return x + ({ int k = 0; again: same(); k = 1; k; });
}
```

```click
verifying "order.c";
int32 f() {
    owns x;
    ensures result == 2;
}
```

```expect
pass
```
