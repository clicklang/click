# a struct pointer casts to and from its initial struct member

By C11 6.7.2.1p15, a pointer to a structure object, suitably converted,
points to its initial member, and vice versa. Direct pointer casts between
an outer struct and an initial embedded struct member verify in both
directions without an intermediate `void *` cast, while accesses still
require full memory ownership of the target fields.

```c filename=a_struct_pointer_casts_to_and_from_its_initial_struct_member.c
struct header {
    int kind;
    int refcount;
};

struct boolean_obj {
    struct header base;
    int flag;
};

int read_flag(struct header *h) {
    struct boolean_obj *b = (struct boolean_obj *)h;
    struct header *back = (struct header *)b;
    return back->kind + b->flag;
}
```

```click
verifying "a_struct_pointer_casts_to_and_from_its_initial_struct_member.c";

int32 read_flag(struct header *h) {
    requires h != 0;
    views *(h as (void *) as (struct boolean_obj *));
    requires h->kind == 1;
    requires (h as (void *) as (struct boolean_obj *))->flag == 41;
    ensures result == 42;
}
```

```expect
pass
```
