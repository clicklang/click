# A large by-value struct parameter does not mix its elements

The false control of `a_large_by_value_struct_parameter_is_bound.md`: the
contract knows a different element from the one returned.

```c filename=table.c
struct table { unsigned char bytes[1048576]; };
int f(struct table t) {
    return t.bytes[1000001];
}
```

```click
verifying "table.c";

int32 f(struct table t) {
    requires t.bytes[1000000] == 5;
    ensures result == 5;
}
```

```expect
fail: result == 5
```
