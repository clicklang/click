# A loop that lengthens a resource does not reach its head

The next pass holds `vec(n, d)` over the `*n` this pass stored, and the cells in
hand are those of the old `*n`.

```c filename=a_loop_that_lengthens_a_resource_does_not_reach_its_head.c
void f(int *n, int *d) {
    int k = 0;
    while (k < 2) {
        *n = 2;
        k = k + 1;
    }
}
```

```click
verifying "a_loop_that_lengthens_a_resource_does_not_reach_its_head.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d) { owns vec(n, d); } by {
    step(); step();
    loop {
        owns vec(n, d);
        invariant 0 <= k;
        invariant k <= 2;
        decreases 2 - k;
    }
    step();
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
