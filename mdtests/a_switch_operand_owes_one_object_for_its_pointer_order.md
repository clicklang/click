# A `switch` operand owes one object for its pointer order

A proof that splits on `x < q` before the `switch` decides the value of its
operand in each arm. It does not show that the comparison is defined, which
needs both pointers in one object (C11 6.5.8p5).

```c filename=a_switch_operand_owes_one_object_for_its_pointer_order.c
int before(int *x, int *q) {
    switch (x < q) {
    case 0:
        return 1;
    default:
        return 2;
    }
}
```

```click
verifying "a_switch_operand_owes_one_object_for_its_pointer_order.c";

int32 before(int32* x, int32* q) {
    owns x[0..1];
    owns q[0..1];
    ensures result != 0;
} by {
    if x < q {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: `step()` is missing prerequisite (pointer comparison requires both pointers in one object (C11 6.5.8p5)): same_allocation(x, q)
```
