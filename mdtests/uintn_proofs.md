# Proofs quantify over one arbitrary unsigned type

```click
import click::integer;

theorem format<T: uintn>(x: T) {
    ensures 8 <= integer::bits<T>();
    ensures integer::bits<T>() <= 128;
    ensures 256 <= integer::modulus<T>();
    ensures integer::max<T>() + 1 == integer::modulus<T>();
    ensures 0 <= to_integer(x);
    ensures to_integer(x) < integer::modulus<T>();
    ensures to_integer(x) <= integer::max<T>();
    ensures to_integer((255 : T)) == 255;
    ensures (0 : T) != (1 : T);
    ensures to_integer((0 - 1 : T)) == integer::max<T>();
}

theorem ring<T: uintn>(x: T, y: T, z: T) {
    ensures (x + y - y : T) == x;
    ensures (x * (y + z) : T) == (x * y + x * z : T);
    ensures (x + -x : T) == 0;
    ensures (x - y : T) == (x + -y : T);
}

theorem step<T: uintn>(x: T) {
    requires to_integer(x) < integer::max<T>();
    ensures (x + 1 : T) > x by {
        deduce(to_integer(x) < integer::max<T>());
    }
}

theorem without_carry<T: uintn>(x: T, y: T) {
    requires to_integer(x) + to_integer(y) < integer::modulus<T>();
    ensures to_integer((x + y : T)) == to_integer(x) + to_integer(y) by {
        deduce(to_integer(x) + to_integer(y) < integer::modulus<T>());
    }
    ensures (x + y : T) >= x by {
        deduce(to_integer(x) + to_integer(y) < integer::modulus<T>());
    }
}

theorem with_carry<T: uintn>(x: T, y: T) {
    requires integer::modulus<T>() <= to_integer(x) + to_integer(y);
    ensures to_integer((x + y : T)) == to_integer(x) + to_integer(y) - integer::modulus<T>() by {
        deduce(integer::modulus<T>() <= to_integer(x) + to_integer(y));
    }
    ensures (x + y : T) < x by {
        deduce(integer::modulus<T>() <= to_integer(x) + to_integer(y));
    }
}

theorem detects_carry<T: uintn>(x: T, y: T) {
    requires (x + y : T) < x;
    ensures integer::modulus<T>() <= to_integer(x) + to_integer(y) by {
        deduce((x + y : T) < x);
    }
}
```

```expect
pass
```
