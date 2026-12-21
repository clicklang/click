# A generic argument has the logical type of a typedef in a C head

```c filename=main.c
typedef long long wide;
wide copy(wide x, long y) {
    return x;
}
```

```click
verifying "main.c";

function identity<T>(x: T) -> T {
    x
}

function argument_type<T>(x: T, y: T) -> type {
    type(T)
}

wide copy(wide x, long y) {
    ensures argument_type(identity(x), y) == type(int64) by {
        step_until(function.exit);
        reveal(argument_type(identity(x), y));
        close();
    }
    ensures type(long long) == type(long);
    ensures result == x;
}
```

```expect
pass
```
