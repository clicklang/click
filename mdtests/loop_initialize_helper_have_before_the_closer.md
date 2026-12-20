# A helper `have` in `initialize` is proved once

The closer can use the fact about `n + 0` to establish any entry obligation.
Expanding the closer leaves that step in its original position. Copying it
into a proof for every invariant used to break replay.

```c filename=loop_initialize_helper_have_before_the_closer.c
int spin(int n) {
    int i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop_initialize_helper_have_before_the_closer.c";

int spin(int n) {
    requires n >= 0;
    ensures n >= 0;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;

        initialize by {
            have n + 0 == n by close();
            close();
        }
        maintain by {
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
