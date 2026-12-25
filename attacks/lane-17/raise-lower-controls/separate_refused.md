# Master fails raise-lower here: the slot goals

```c filename=separate_refused.c
void f(int *n, int *d, int *slot) { }
```

```click
verifying "separate_refused.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    requires *n == 1;
    requires slot == &d[1];
} by {
    have separate(vec(n, d), memory(*slot)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
