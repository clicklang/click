# A typed load argument infers a generic type parameter

`load<T>(p)` states the type it reads, so a generic call takes its type
parameter from it: `pick(result, load<int32>(p))` instantiates `T` as `int32`,
though `result` gives it no type. This is also how a raised fact
spells a read (`old(load<int32>(p))`), so the fact lowers back.

```c filename=a_typed_load_argument_infers_a_generic_type_parameter.c
int32 first(int32 *p) {
    return p[0];
}
```

```click
verifying "a_typed_load_argument_infers_a_generic_type_parameter.c";

function pick<T>(x: T, y: T) -> T {
    x
}

int32 first(int32 *p) {
    views p[0..1];
    ensures pick(load<int32>(p), load<int32>(p)) == pick(result, load<int32>(p));
}
```

```expect
pass
```
