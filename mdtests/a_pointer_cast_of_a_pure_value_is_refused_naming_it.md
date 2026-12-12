# A pointer cast of a pure value is refused naming it

`id(n) as (int32 *)` casts the value of a pure function, which has no C form.
Its operand cannot be checked as a C pointer cast operand, so the fact is
refused naming that operand. Click once refused it as an `int32` operand, the
type of a placeholder it stood in for the value.

```c filename=same.c
int *same(int *p, long n) {
    return p;
}
```

```click
function id(x: Integer) -> Integer { x }

resource r(p: int32*, n: int64) {
    owns *p;
    fact p == (id(n) as (int32 *));
}

verifying "same.c";
int32* same(int32* p, int64 n) {
    owns r(p, n);
    ensures result == p;
}
```

```expect
fail: a pointer cast in resource `r` fact checks its operand as a C expression, and `id(n)` has none
```
