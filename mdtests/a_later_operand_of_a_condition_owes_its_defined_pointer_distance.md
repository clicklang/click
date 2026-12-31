# A later operand of a condition owes its defined pointer distance

The right operand of `&&` is evaluated only where the left one holds, and there
`x - q` owes `defined(x - q)` (C11 6.5.6p9). The guard `n > 0` does not prove
it, and what the branch learns from the subtraction does not either.

```c filename=a_later_operand_of_a_condition_owes_its_defined_pointer_distance.c
int same(int *x, int *q, int n) {
    if (n > 0 && x - q == 0) {
        return 1;
    }
    return 2;
}
```

```click
verifying "a_later_operand_of_a_condition_owes_its_defined_pointer_distance.c";

int32 same(int32* x, int32* q, int32 n) {
    owns x[0..1];
    owns q[0..1];
    ensures result != 0;
}
```

```expect
fail: missing condition prerequisite (pointer subtraction requires both pointers in one object, at a distance that fits ptrdiff_t (C11 6.5.6p9)): `defined(x - q)`
```
