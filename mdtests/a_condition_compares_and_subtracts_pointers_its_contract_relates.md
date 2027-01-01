# A condition compares and subtracts pointers its contract relates

The requirements `same_allocation(x, q)` and `defined(x - q)` are what the
order and the subtraction of two pointers owe. Stated in the contract, they
prove the conditions of an `if`, an `else if`, the right operand of `&&`, and
a second use after the first `if`.

```c filename=a_condition_compares_and_subtracts_pointers_its_contract_relates.c
int order(int *x, int *q, int n) {
    if (x < q) {
        return 1;
    } else if (x > q) {
        return 2;
    }
    return 3;
}

int distance(int *x, int *q, int n) {
    int r = 0;
    if (x - q == 0) {
        r = 1;
    }
    if (n > 0 && x - q > 4) {
        return r + 1;
    }
    return r;
}
```

```click
verifying "a_condition_compares_and_subtracts_pointers_its_contract_relates.c";

int32 order(int32* x, int32* q, int32 n) {
    owns x[0..1];
    owns q[0..1];
    requires same_allocation(x, q);
    ensures 1 <= result and result <= 3;
}

int32 distance(int32* x, int32* q, int32 n) {
    owns x[0..1];
    owns q[0..1];
    requires defined(x - q);
    ensures 0 <= result and result <= 2;
}
```

```expect
pass
```
