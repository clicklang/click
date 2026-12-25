# `defined(&q[3])` is not a theorem about every pointer

The theorem has no object for `q`. Applied to a two-element array it used to
give `false`.

```c filename=run.c
int f(void) { int a[2]; a[0] = 1; return 0; }
```

```click
verifying "run.c";

theorem t(q: int32*) {
    ensures defined(&q[3]) by { close(); }
}

int32 f() { ensures result == 7; } by {
    step(); step(); apply(t(a)); step_until(function.exit); close();
}
```

```expect
fail: cannot claim an element's address
```
