# Retained call arguments preserve mathematical conditional guards

```click quick-solve
import click::c::stdio;

theorem retained_guard(v: uint64, width: uint64, k: uint64) {
    ensures 48u8 <= stdio::padded_digit(v, width, 48u8, k) by {
        reveal(stdio::padded_digit(v, width, 48u8, k));
        rewrite(stdio::padded_digit(v, width, 48u8, k),
            if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
                48u8
            } else {
                stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))
            }
        );
        if to_integer(k) < to_integer((stdio::padded_length(v, width) - stdio::decimal_length(v))) {
            have (if to_integer(k) < to_integer((stdio::padded_length(v, width) - stdio::decimal_length(v))) { 48u8 } else { stdio::decimal_digit(v, (k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))) }) == 48u8 by {
                close();
            }
            rewrite((if to_integer(k) < to_integer((stdio::padded_length(v, width) - stdio::decimal_length(v))) { 48u8 } else { stdio::decimal_digit(v, (k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))) }), 48u8);
            close();
        } else {
            apply(stdio::decimal_digit_lower_bound(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
            deduce(not (to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v))), 48u8 <= stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
        }
    }
}
```

```expect
pass
```
