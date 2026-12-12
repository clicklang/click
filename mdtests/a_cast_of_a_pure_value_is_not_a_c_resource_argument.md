# A cast of a pure value is not a C resource argument

A declared resource's argument is a C value. `inc(n) as int32` casts the
value of a pure function, which has no C form, so it is refused rather than
lowered to a placeholder. Click once passed `0` for it, and this contract
verified `result == 0` although `cell` states `*p == n + 1`.

```c filename=get.c
int get(int *p, int n) {
    return *p;
}
```

```click
function inc(x: Integer) -> Integer { x + 1 }

resource cell(p: int32*, k: int32) {
    owns *p;
    fact *p == k;
}

verifying "get.c";
int32 get(int32* p, int32 n) {
    owns cell(p, inc(n) as int32);
    ensures result == 0;
}
```

```expect
fail: a C operation on a value with no C form is not a C resource argument
```
