# Exact readings follow from range and canonical representatives

```click
import click::integer;

theorem unique<T: uintn>(x: T, y: T) {
    requires to_integer(x) == to_integer(y);
    ensures x == y by {
        deduce(to_integer(x) == to_integer(y));
    }
}

theorem distinct<T: uintn>(x: T, y: T) {
    requires to_integer(x) != to_integer(y);
    ensures x != y by {
        check_uintn(to_integer(x) != to_integer(y));
    }
}

theorem translations<T: uintn>(x: T, y: T, b: T) {
    requires (x + b : T) == (y + b : T);
    ensures x == y by {
        deduce((x + b : T) == (y + b : T));
    }
}

theorem no_borrow<T: uintn>(x: T, y: T) {
    requires y <= x;
    ensures to_integer((x - y : T)) == to_integer(x) - to_integer(y) by {
        deduce(y <= x);
    }
}

theorem borrow<T: uintn>(x: T, y: T) {
    requires x < y;
    ensures to_integer((x - y : T)) == to_integer(x) - to_integer(y) + integer::modulus<T>() by {
        check_uintn(x < y);
    }
}

theorem product<T: uintn>(x: T, y: T) {
    requires to_integer(x) * to_integer(y) < integer::modulus<T>();
    ensures to_integer((x * y : T)) == to_integer(x) * to_integer(y) by {
        deduce(to_integer(x) * to_integer(y) < integer::modulus<T>());
    }
}

theorem equal_doubles() {
    let x: uint8 = 0;
    let y: uint8 = 128;
    ensures (2 * x : uint8) == (2 * y : uint8);
    ensures x != y;
}
```

```expect
pass
```
