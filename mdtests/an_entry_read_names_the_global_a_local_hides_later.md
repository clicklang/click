# An entry read names the global a local hides later

Inside the block, `y` is the local and `old(y)` and `at(...)` at a point before
the block read the global, at the global's address. A binder of the same name
keeps its own value, and `program::y` under it is still the global.

```c filename=hidden_global.c
int y = 6;

int f(int k) {
    int *p;
    p = &y;
    k = 1;
    if (k == 1) {
        int y;
        y = 3;
        k = 4;
        return k;
    }
    return 0;
}
```

```click
verifying "hidden_global.c";

int32 f(int32 k) {
    views y;
    requires y == 6;
    ensures result == 4;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    have y == 3 by close();
    have old(y) == 6 by close();
    have at(statement(2).entry, y) == 6 by close();
    have old(&y) == p by close();
    have at(statement(2).entry, &y) == p by close();
    have forall (y: int32) { y == 1 implies old(y) == 1 } by close();
    have forall (y: int32) { y == 1 implies old(program::y) == 6 } by close();
    have forall (y: int32) { y == 1 implies at(statement(2).entry, program::y) == 6 } by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
