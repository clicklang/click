# Signed generic literals retain a single range at an inline context and a typed let

```click
import click::range;
function lower<T: intn>() -> T { -128 }
function upper<T: intn>() -> T { (127 : T) }

theorem typed<T: intn>(x: T, y: T) {
    let low: T = -128;
    let high: T = 127;
    let s: Integer = x + y;
    requires x < y;
    ensures low == (-128 : T);
    ensures high == (127 : T);
    ensures to_integer(low) == -128 by { apply(range::signed_byte<T>(-128)); close(); }
    ensures to_integer(high) == 127 by { apply(range::signed_byte<T>(127)); close(); }
    ensures lower<T>() == low by { reveal(lower<T>()); close(); }
    ensures upper<T>() == high by { reveal(upper<T>()); close(); }
    ensures s == (x + y : Integer);
    ensures s == IntRange::value(x) + IntRange::value(y);
    ensures IntRange::value(x) == to_integer(x);
    ensures to_integer(x) < to_integer(y);
}

theorem compare_zero<T: intn>(x: T) {
    requires x < 0;
    ensures to_integer(x) < 0 by {
        apply(range::signed_byte<T>(0));
        have to_integer(x) < IntRange::value((0 : T));
        close();
    }
}

theorem specializing(x: int8, y: int8) {
    requires x < y;
    ensures to_integer(x) < to_integer(y) by { apply(typed(x, y)); close(); }
}
```

```expect
pass
```
