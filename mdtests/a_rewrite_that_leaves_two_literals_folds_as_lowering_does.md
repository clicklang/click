# A rewrite that leaves two literals folds as lowering does

`rewrite(x, 22807223u32)` substitutes the literal into `x | 2684354560u32`,
leaving an operation on two written literals. Lowering folds such an
operation to its value, so the rewritten goal states that value,
`2707161783u32 == y`, and raising it lowers back to the same goal. The
original row came from the PCG client's output check.

```c filename=or_literal.c
unsigned f(unsigned x, unsigned y) { return x | 2684354560u; }
```

```click
verifying "or_literal.c";
uint32 f(uint32 x, uint32 y) {
    requires x == 22807223u32;
    requires y == 2707161783u32;
    ensures result == y;
} by {
    step();
    have (x | 2684354560u32) == y by {
        rewrite(x, 22807223u32);
        close();
    }
}
```

```expect
pass
```
