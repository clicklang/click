# An evaluation that gives no value claims nothing

Evaluation stops without a value both where C is undefined and where Click
cannot decide, so `defined(...)` of such an operation is refused instead of
read as false. Entry would assume a false claim, and with it anything.

```c filename=run.c
int g1;
int g2;
int f(void) { return 0; }
```

```click
verifying "run.c";

int32 f() {
    requires defined(&g1 - &g2);
    ensures 0 == 1;
}
```

```expect
fail: could not lower requirement `defined((&g1 - &g2))`
```
