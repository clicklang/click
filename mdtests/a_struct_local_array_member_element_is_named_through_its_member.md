# A struct local's array member element is named through its member

A callee writes element 1 of `b.v` through `&b`, so after the call the caller
knows `b.v[1]` and `b.v[2]` only as reads at the call's effect. The expansion
names each read through the local's member, `b->v[1]`, from the local's
retained binding and declared layout. It used to print the read through a byte
view of the object, `load<uint32>(((b as (uint8 *)) + (1 * 4)))`, which takes
the object's value where its address is meant; Rust lowering refuses that
form for a struct such as `U32X4`. The proof below is the implicit one that
the expansion rewrites.

```c filename=a_struct_local_array_member_element_is_named_through_its_member.c
struct lanes { uint32 v[4]; };
void scale(struct lanes *p) { p->v[1] = p->v[1] * 4u; }
uint32 f(uint32 x) {
    struct lanes b;
    b.v[0] = x;
    b.v[1] = x;
    b.v[2] = x;
    b.v[3] = x;
    scale(&b);
    uint32 r = b.v[1] + b.v[2];
    return r;
}
```

```click
verifying "a_struct_local_array_member_element_is_named_through_its_member.c";
void scale(struct lanes* p) {
    owns p->v[0..4];
    requires p->v[1] <= 1000u32;
    ensures p->v[1] <= 4000u32;
    ensures p->v[2] == old(p->v[2]);
}
uint32 f(uint32 x) {
    requires x <= 1000u32;
    ensures result <= 5000u32;
}
```

```expect
pass
```
