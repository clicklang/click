# a C recursion measure may be a mathematical Integer

The function-level `decreases` slot takes the same two carriers the loop slot
takes. `level` returns a mathematical `Integer`, so the measure Click reads at
`drain`'s own entry and again at each call to `drain` inside it is an
`Integer`, and the two members the call owes are built over `Integer`: the
callee's measure is nonnegative, and it is strictly below the entry value.
That is the same argument an int32 measure makes, in the carrier a counting
measure naturally has.

Nothing analyses the body. The descent is an ordinary verification condition at
the recursive `step()`, stated by the proof exactly as a precondition is. The
application is opaque, so each `have` unfolds it, and the prelude's int32-to-
Integer theorems carry the int32 the C counts into the Integer the measure
names.

```c filename=c_decreases_integer_measure_recursion.c
int32 drain(int32 n) {
    int32 result;
    if (n > 0) {
        result = drain(n - 1);
        return result;
    }
    return 0;
}
```

```click
import click::integer;
verifying "c_decreases_integer_measure_recursion.c";

function level(n: int32) -> Integer {
    to_integer(n)
}

int32 drain(int32 n) {
    decreases level(n);
    requires n >= 0;
    ensures result == 0;
} by {
    step();
    branch {
        true => {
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
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    close();
}
```

```expect
pass
```
