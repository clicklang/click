# A struct member's equality is not its address's

`shift` changes `s->at.x`, so the embedded struct is not what it was. The
address of the member is the same, which `s->at == old(s->at)` does not say.

```c filename=a_struct_member_equality_is_not_its_address.c
struct point { int32 x; int32 y; };
struct shape { struct point at; int32 kind; };

void shift(struct shape* s) {
    s->at.x = 1;
}
```

```click
verifying "a_struct_member_equality_is_not_its_address.c";

void shift(struct shape* s) {
    owns *s;
    requires s->at.x == 0;
    ensures s->at == old(s->at);
}
```

```expect
fail: did not retain a complete proof
```
