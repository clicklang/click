# probe

```c filename=probe.c
void f(int *n, int *d, int *slot) { *n = 0; }
```

```click
verifying "probe.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) {
    owns *n; owns d[0..2];
    requires slot == &d[1];
} by {
    have separate(vec(n, d), memory(*slot)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
