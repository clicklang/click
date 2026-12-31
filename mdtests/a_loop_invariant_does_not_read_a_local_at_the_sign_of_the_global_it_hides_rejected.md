# A loop invariant does not read a local at the sign of the global it hides

The local is 4000000000. Read as signed, the same bits would be below 5.

```c filename=a_loop_invariant_does_not_read_a_local_at_the_sign_of_the_global_it_hides_rejected.c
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
verifying "a_loop_invariant_does_not_read_a_local_at_the_sign_of_the_global_it_hides_rejected.c";

int32 f(int32 n) {
    owns s;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant s < 5;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `s < 5`
```
