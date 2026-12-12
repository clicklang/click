# An Integer rewrite that leaves two literals folds as lowering does

`rewrite(to_integer(x), 0)` substitutes the literal into the `int32`
operation `x + 2`, leaving an operation on two written literals. Lowering
folds such an operation to its value, so the rewritten goal states that
value, `2 == y`, and raising it lowers back to the same goal. The original
row came from the smart closer's rewrite of a count in the bounded pool
example.

```c filename=add_literal.c
int f(int x, int y) { return x + 2; }
```

```click
verifying "add_literal.c";
int32 f(int32 x, int32 y) {
    requires x == 0;
    requires y == 2;
    ensures result == y;
} by {
    step();
    have to_integer(x + 2) == to_integer(y) by {
        rewrite(to_integer(x), 0);
        close();
    }
}
```

```expect
pass
```
