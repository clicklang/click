# A loop-head value is named at its head however long the loop body

A failure report names a value no current local holds by the recorded point
that introduced it, `at(point, local)`, from the recorded states' value
index. The value a nested `do ... while` loop's head gives `s` is
`at(loop(1).head, s)` after the loop, even when its body records more
states than the report's window of recent states.

```c filename=a_loop_head_value_is_named_at_its_head_however_long_the_loop_body.c
unsigned f(unsigned m) {
    unsigned s = 0u;
    unsigned t = 0u;
    while (m > 0u) {
        unsigned n = 1u;
        do {
            s = s + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
            t = t + 1u;
        } while (--n);
        s = 0u;
        t = 0u;
        m = m - 1u;
    }
    return s;
}
```

```click
verifying "a_loop_head_value_is_named_at_its_head_however_long_the_loop_body.c";

uint32 f(uint32 m) {
    ensures result == 0u32;
} by {
    step_until(loop(0).entry);
    loop {
        decreases m;
        invariant s == 0u32;
        maintain by {
            step_until(loop(1).entry);
            loop {
                decreases n;
                invariant n == 1u32;
                invariant s <= 1u32;
                        maintain by {
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    step();
                    close();
                }
            }
            have s == 7u32 by deduce(s <= 1u32);
            close();
        }
    }
    close();
}
```

```expect
fail: goal: to_integer(at(loop(1).head, s) + 1u32) == 7u32
```
