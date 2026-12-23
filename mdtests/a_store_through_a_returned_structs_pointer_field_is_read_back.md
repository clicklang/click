# A store through a returned struct's pointer field is read back

The true claim for [the refused one](a_returned_structs_pointer_field_is_read_after_the_call.md):
the store through `g.s` writes `x`.

```c filename=returned_struct_pointer.c
struct G { int *s; };

struct G mk(int *s) {
    struct G g;
    g.s = s;
    return g;
}

int f(void) {
    int x = 1;
    struct G g = mk(&x);
    *g.s = 5;
    return x;
}
```

```click
verifying "returned_struct_pointer.c";

struct G mk(int32* s) {
    ensures result.s == s;
}

int32 f() {
    ensures result == 5;
}
```

```expect
pass
```
