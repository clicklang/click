# A call shows `requires defined(p + i)`

`g` forms `p + i`. `f` knows nothing about `p`, so it cannot show that the sum
stays inside `p`'s object or one past its end.

```c filename=run.c
int g(int *p, int i) { int *q = p + i; return 0; }
int f(int *p) { return g(p, 7); }
```

```click
verifying "run.c";

int32 g(int32* p, int32 i) { requires defined(p + i); ensures result == 0; }

int32 f(int32* p) { ensures result == 0; }
```

```expect
fail: precondition clause 1 of `g`
```
