# A resource fact over a cast of a pure value is a type error

`id(n) as int64` in a resource fact lowers `id(n)` as a C value, which a pure
function returning an `Integer` does not have. The fact is refused as a type
error naming the function, as a child argument over one is
(`resource_child_pure_arguments_non_c.md`). Click once reported it as an
unclassified internal error.

```c filename=same.c
int *same(int *p, long n) {
    return p;
}
```

```click
function id(x: Integer) -> Integer { x }

resource r(p: int32*, n: int64) {
    owns *p;
    fact n == (id(n) as int64);
}

verifying "same.c";
int32* same(int32* p, int64 n) {
    owns r(p, n);
    ensures result == p;
}
```

```expect
fail: function `id` does not return a C value
```
