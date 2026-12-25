# A declared struct result has only its contract's fields

The contract of `make` gives the result's `x` and says nothing of `y`.

```c filename=a_declared_struct_result_has_only_its_contracts_fields.c
struct pair { int32 x; int32 y; };

struct pair make(int32 a);

int32 other_field() {
    struct pair p = make(3);
    return p.y;
}
```

```click
verifying "a_declared_struct_result_has_only_its_contracts_fields.c";

extern struct pair make(int32 a) {
    ensures result.x == a;
}

int32 other_field() {
    ensures result == 3;
}
```

```expect
fail: `ensures result == 3` failed
```
