# A struct local read as a value names its fields

`r` is a struct local, an object with no C value of its own. A contract that
reads `r` as a value at a point where `r` lives is refused with a pointer to
its fields, not as an unbound name; `at(statement(0).exit, r.a)` reads one.

```c filename=struct_local_value.c
struct pair { uint32 a; uint32 b; };

struct pair make(uint32 x) {
    struct pair r;
    r.a = x;
    r.b = x;
    return r;
}

uint32 g(uint32 x) {
    struct pair r = make(x);
    return r.a;
}
```

```click
verifying "struct_local_value.c";

struct pair make(uint32 x) {
    ensures result.a == x;
    ensures result.b == x;
}

uint32 g(uint32 x) {
    ensures result == at(statement(0).exit, r);
}
```

```expect
fail: `r` is a struct; name a field as `r.field`
```
