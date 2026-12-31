# A step from a stated position takes its bound over Integers

The contract states the position `n + 1` and bounds `i` by `n * 1`. The step does
not work out the product. One line compares the two offsets over Integers, and
the step reads that.

```c filename=a_step_from_a_stated_position_takes_its_bound_over_integers.c
int f(unsigned char *y, unsigned long i, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)y;
    unsigned char *q = b + i;
    return q == q;
}
```

```click
verifying "a_step_from_a_stated_position_takes_its_bound_over_integers.c";
int32 f(uint8* y, uint64 i, uint64 n) {
    requires 0 <= n;
    requires n <= 1000;
    requires 0 <= i;
    requires i <= n * 1;
    requires defined((y as (uint8*)) + (n + 1));
    ensures result == 1;
} by {
    have to_integer(i) <= to_integer(n + 1);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
