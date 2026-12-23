# A local takes the name it hides once it has a value

Before the block, `y` is the parameter. After `y = 3` in the block it is the
inner local.

```c filename=hidden_parameter.c
int f(int y, int k) {
    if (k == 0) {
        int y;
        k = 4;
        y = 3;
        k = y;
    }
    return k;
}
```

```click
verifying "hidden_parameter.c";

int32 f(int32 y, int32 k) {
    requires y == 6 and k == 0;
    ensures at(statement(0).entry, y) == 6;
    ensures at(statement(0).statement(3).entry, y) == 3;
    ensures result == 3;
}
```

```expect
pass
```
