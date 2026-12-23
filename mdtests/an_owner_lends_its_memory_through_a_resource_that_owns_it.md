# An owner lends its memory through a resource that owns it

`f` folds the memory it owns into `tb` and lends that to `get`, which only views
it. Afterwards `f` has the memory back and can write it.

```c filename=main.c
int get(int* t) {
    return *t;
}

int f(int* t) {
    *t = 3;
    int r = get(t);
    *t = 4;
    return r;
}
```

```click filename=main.click
resource tb(t: int32*) {
    owns *t;
}

verifying "main.c";

int32 get(int32* t) {
    views tb(t);
    ensures result == *t;
} by {
    observe(tb(t));
    step();
    close();
}

int32 f(int32* t) {
    owns *t;
    ensures result == 3;
} by {
    step();
    fold(tb(t));
    step();
    unfold(tb(t));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
