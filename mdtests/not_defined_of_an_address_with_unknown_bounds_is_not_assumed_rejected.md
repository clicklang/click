# `not defined(&q[3])` is no fact about a pointer whose object is unknown

Read as `false` on entry, the requirement proved anything about `g`, and `f`
met it with a null pointer.

```c filename=run.c
int g(int *q) { return 0; }
int f(void) { return g(0); }
```

```click
verifying "run.c";

int32 g(int32* q) { requires not defined(&q[3]); ensures result == 7; }

int32 f() { ensures result == 7; }
```

```expect
fail: cannot claim an element's address
```
