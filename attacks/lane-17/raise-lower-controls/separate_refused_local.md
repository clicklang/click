# Master fails raise-lower here: a local variable

```c filename=separate_refused_local.c
void f(int *d, int *slot) {
    int x;
    int *p;
    x = 2;
    p = &x;
    x = 2;
}
```

```click
verifying "separate_refused_local.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* d, int32* slot) {
    owns d[0..2];
    requires slot == &d[1];
} by {
    step(); step(); step(); step();
    fold(vec(&x, d));
    have separate(vec(&x, d), memory(*slot)) by close();
    unfold(vec(&x, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
