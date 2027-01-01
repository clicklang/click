# A condition owes the defined distance of its pointer subtraction

`x - q` is undefined for pointers into two objects (C11 6.5.6p9), in the
condition of an `if` as in any statement. The branch does not take
`defined(x - q)` from the subtraction it is owed for. Without a requirement
that states it, `near` is refused at its `if`; so is `far`.

Here `run` passes the end of one array and the start of its neighbour. gcc
replaces the comparison in one of the two functions by a constant and not the
other, so at `-O1` they differ and `run` returns 1, not 0.

```c filename=a_condition_owes_the_defined_distance_of_its_pointer_subtraction.c
int a[1], b[1];
static int near(int *x, int *q) {
    if (x - q == 0) return 1;
    return 0;
}
static int far(int *x, int *q, int n) {
    if (n > 0) return far(x, q, n - 1);
    if (x - q == 0) return 1;
    return 0;
}
static int differ(int *x, int *q, int n) {
    int s = near(x, q);
    int t = far(x, q, n);
    if (s != t) return 1;
    return 0;
}
int run(int n) {
    int d = differ(a + 1, b, n);
    int e = differ(b + 1, a, n);
    return d + e;
}
```

```click
verifying "a_condition_owes_the_defined_distance_of_its_pointer_subtraction.c";
int32 near(int32* x, int32* q) {
    ensures defined(x - q);
    ensures x - q == 0 implies result == 1;
    ensures x - q != 0 implies result == 0;
}
int32 far(int32* x, int32* q, int32 n) {
    requires n >= 0;
    decreases n;
    ensures defined(x - q);
    ensures x - q == 0 implies result == 1;
    ensures x - q != 0 implies result == 0;
}
int32 differ(int32* x, int32* q, int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    step_until(statement(2).entry);
    if x - q == 0 {
        have s == 1 by { close(); }
        have t == 1 by { close(); }
        have s == t by { close(); }
        step_until(function.exit);
        close();
    } else {
        have s == 0 by { close(); }
        have t == 0 by { close(); }
        have s == t by { close(); }
        step_until(function.exit);
        close();
    }
}
int32 run(int32 n) { requires n >= 0; ensures result == 0; }
```

```expect
fail: `branch` is missing condition prerequisite (pointer subtraction requires both pointers in one object, at a distance that fits ptrdiff_t (C11 6.5.6p9)): `defined(x - q)`
```
