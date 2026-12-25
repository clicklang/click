# A large struct copy does not mix its elements

The false control of `a_struct_with_a_large_int_array_is_copied.md`: the copied
element is compared with another element of the source.

```c filename=copy.c
struct table { int items[262144]; };
struct table shared;
int f(void) {
    struct table own;
    own = shared;
    return own.items[200000] == shared.items[200001];
}
```

```click
verifying "copy.c";

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 0, right side evaluated to 1
```
