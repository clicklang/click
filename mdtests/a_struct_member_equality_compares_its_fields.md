# A struct member's equality compares its fields

`to->at` is the value of the embedded struct, so `to->at == from->at` says
that every field of one equals the same field of the other, and
`to->kind == old(to->kind)` is separate from it.

```c filename=a_struct_member_equality_compares_its_fields.c
struct point { int32 x; int32 y; };
struct shape { struct point at; int32 kind; };

void move(struct shape* to, const struct shape* from) {
    to->at = from->at;
}
```

```click
verifying "a_struct_member_equality_compares_its_fields.c";

void move(struct shape* to, const struct shape* from) {
    owns *to;
    views *from;
    ensures to->at == from->at;
    ensures to->kind == old(to->kind);
}
```

```expect
pass
```
