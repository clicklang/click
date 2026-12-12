# a loop measure may be a mathematical Integer

The measure is `Integer`-valued, not int32. A counting measure over an array
range is naturally an `Integer` -- an int32 fold's `+` is partial in
specifications, so its bounds are unprovable at a symbolic length -- so the
`decreases` slot takes either carrier. The kernel builds the same two members
it builds for an int32 measure, `0 <= m` and `m_post < m_pre`, over `Integer`
instead: `<` on the nonnegative Integers is well founded for the same reason
`<` on the nonnegative int32s is.

Nothing else moves. The kernel still evaluates the one declared component at
the iteration's entry state and again at the back edge, and the proof still
owes exactly those two members. It states them before the body's step, where
they are ordinary Integer goals, so the closer has them as exact facts; the
bridge from the int32 the C counts to the Integer the measure names is the
prelude's, not the measure's.

```c filename=loop_decreases_integer_measure.c
int32 drain(int32 n) {
    while (n > 0) {
        n = n - 1;
    }
    return n;
}
```

```click
import click::integer;
verifying "loop_decreases_integer_measure.c";

function level(n: int32) -> Integer {
    to_integer(n)
}

int32 drain(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        decreases level(n);
        invariant 0 <= n;
        initialize by { close(); }
        maintain by {
            have 0 <= to_integer(n - 1);
            have 1 <= n by {
                deduce(
                    n > 0
                );
            }
            have defined(n - 1) by {
                have defined(n - 1);
                close();
            }
            have 0 <= level(n - 1) by {
                reveal(level(n - 1));
                rewrite(level(n - 1), to_integer(n - 1));
            }
            have level(n - 1) < level(n) by {
                reveal(level(n - 1));
                rewrite(level(n - 1), to_integer(n - 1));
                reveal(level(n));
                rewrite(level(n), to_integer(n));
                have to_integer(n - 1) == to_integer(n) - to_integer(1);
                deduce(
                    to_integer(n - 1) == to_integer(n) - to_integer(1)
                );
            }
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
