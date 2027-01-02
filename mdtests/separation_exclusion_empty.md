# An empty common child does not conflict

```c filename=guards.c
void example(int *x, int *y, int a, int b) {}
```

```click
verifying "guards.c";

void example(int32* x, int32* y, int32 a, int32 b) {
    requires separate(memory(x[0..2]), memory(y[0..2]));
    requires a == 7 implies contains(memory(x[0..2]), memory(x[0..0]));
    requires b != 4 implies contains(memory(y[0..2]), memory(x[0..0]));
    ensures not (a == 7 and b != 4);
} by {
    have not (a == 7 and b != 4) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `not (a == 7 and b != 4)`
```
