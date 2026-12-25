# A nested block's local does not answer for a later local of its name

The block's `y` has ended when the outer `y` is declared, so after that
declaration `y` is the outer one, which holds 3.

```c filename=later_local.c
int f(int k) {
    {
        int y = 5;
        k = y;
    }
    int y = 3;
    k = y;
    return y;
}
```

```click
verifying "later_local.c";

int32 f(int32 k) {
    ensures at(statement(3).entry, y) == 5;
}
```

```expect
fail: at(statement(3).entry, y) == 5
```
