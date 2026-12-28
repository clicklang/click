# One past an object does not read the next object

`a + 1` and `b` can have equal addresses. That does not make `a[1]` a name for
`b[0]`: `put` frames `a[1]` because it writes only `b`, and would then keep the
value `b[0]` had before the write. Where the linker places the arrays side by
side, `g` returns 5.

```c filename=adjacent_globals.c
int a[1];
int b[1];
int same(void) { return 0; }
int put(void) { b[0] = 5; return 0; }
int g(void) { b[0] = 1; same(); put(); same(); return b[0]; }
```

```click
verifying "adjacent_globals.c";
int32 same() { views b[0..1]; requires address(a + 1) == address(b); ensures a[1] == b[0]; }
int32 put() { owns b[0..1]; ensures a[1] == old(a[1]); }
int32 g() { owns b[0..1]; requires address(a + 1) == address(b); ensures result == 1; }
```

```expect
fail: a[1] == b[0]
```
