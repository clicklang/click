# A cast of a C value is a C resource argument

The control of
[`a_cast_of_a_pure_value_is_not_a_c_resource_argument.md`](a_cast_of_a_pure_value_is_not_a_c_resource_argument.md).
`n as int32` casts the parameter `n`, which has a C form, so the cast is the
resource's argument and `*p` is that converted value.

```c filename=get.c
int get(int *p, long n) {
    return *p;
}
```

```click
resource cell(p: int32*, k: int32) {
    owns *p;
    fact *p == k;
}

verifying "get.c";
int32 get(int32* p, int64 n) {
    owns cell(p, n as int32);
    ensures result == (n as int32);
}
```

```expect
pass
```
