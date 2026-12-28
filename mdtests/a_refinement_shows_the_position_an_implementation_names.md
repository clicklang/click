# a refinement shows the position its implementation requires

`K` requires `defined(p + i)`, so it lets `h` form that pointer. The refinement's goal
states the claim as the contract writes it.

```c filename=run.c
int h(int *p, int i) { int *t = p + i; return 0; }
int use(int (*f)(int *, int), int *p) { return f(p, 2); }
int top(int *p) { return use(&h, p); }
```

```click
verifying "run.c";
contract int32 K(int32* p, int32 i) { requires defined(p + i); ensures result == 0; }
int32 h(int32* p, int32 i) { requires defined(p + i); ensures result == 0; }
theorem h_is_k() { ensures K(&h) by { reveal(K(&h)); close(); } }
int32 use(int32 (*f)(int32*, int32), int32* p) { requires K(f); requires defined(p + 2); ensures result == 0; }
int32 top(int32* p) { requires defined(p + 2); ensures result == 0; } by { apply(h_is_k()); step_until(function.exit); close(); }
```

```expect
pass
```
