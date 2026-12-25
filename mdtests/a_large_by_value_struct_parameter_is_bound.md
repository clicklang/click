# A large by-value struct parameter is bound

The array is one mebibyte. The parameter's entry state holds it as one range,
and its elements are still the ones the contract names.

```c filename=table.c
struct table { unsigned char bytes[1048576]; };
int f(struct table t) {
    t.bytes[7] = 1;
    return t.bytes[1000000];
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
pass
```
