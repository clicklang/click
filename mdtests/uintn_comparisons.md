# Exact observation and equality at a rigid unsigned type

```click
function observe<T: uintn>(x: T) -> Integer { to_integer(x) }

theorem order<T: uintn>(x: T, y: T) {
    requires x < y;
    ensures to_integer(x) < to_integer(y);
    ensures observe(x) < observe(y) by {
        reveal(observe(x));
        reveal(observe(y));
        close();
    }
}

theorem exact<T: uintn>(x: T) {
    ensures type_of((x + 1 : Integer)) == type(Integer);
    ensures x + 1 > x;
}
```

```expect
pass
```
