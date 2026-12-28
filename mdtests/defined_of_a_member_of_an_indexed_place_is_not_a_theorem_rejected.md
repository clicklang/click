# `defined(&q[3].c)` claims the index too

The member's address is inside `q[3]`, which a two-element array does not have.

```c filename=run.c
struct S { int b; int c; };
int f(void) { struct S x[2]; x[0].b = 1; return 0; }
```

```click
verifying "run.c";

theorem t(q: struct S*) {
    ensures defined(&q[3].c) by { close(); }
}

int32 f() { ensures result == 7; } by {
    step(); step(); apply(t(x)); step_until(function.exit); close();
}
```

```expect
fail: could not establish `defined(&(q[3]->c))`
```
