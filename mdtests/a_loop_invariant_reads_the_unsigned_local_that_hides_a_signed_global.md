# A loop invariant reads the unsigned local that hides a signed global

The local is in scope at the loop, so the invariant compares it as unsigned.

```c filename=a_loop_invariant_reads_the_unsigned_local_that_hides_a_signed_global.c
int s;

int f(int n) {
    s = -1;
    {
        unsigned int s = 4000000000u;
        int i = 0;
        while (i < 3) {
            i = i + 1;
        }
    }
    return 0;
}
```

```click
verifying "a_loop_invariant_reads_the_unsigned_local_that_hides_a_signed_global.c";

int32 f(int32 n) {
    owns s;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant s > 5;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
