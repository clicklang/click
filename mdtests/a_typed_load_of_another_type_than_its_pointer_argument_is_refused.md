# A typed load of another type than its pointer argument is refused

The negative of
`mdtests/a_typed_load_argument_infers_a_generic_type_parameter.md`: a typed
load's stated type is unified with the type parameter its pointer argument
fixes, so `count(p, 0, 1, load<uint8>(p))` with `p` an `int32 *` is refused
rather than read at either type.

```c filename=a_typed_load_of_another_type_than_its_pointer_argument_is_refused.c
int32 first(int32 *p) {
    return p[0];
}
```

```click
import click::permutation;

verifying "a_typed_load_of_another_type_than_its_pointer_argument_is_refused.c";

int32 first(int32 *p) {
    views p[0..1];
    ensures permutation::count(p, 0, 1, load<uint8>(p)) == 1;
}
```

```expect
fail: type parameter `T` is both
```
