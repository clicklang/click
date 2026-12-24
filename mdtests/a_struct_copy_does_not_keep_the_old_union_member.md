# A struct copy does not keep the old union member

`*to = *from` replaces `to->payload`. Its value before the copy is not the one
read after it.

```c filename=a_struct_copy_does_not_keep_the_old_union_member.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 copied(struct packet *from, struct packet *to) {
    *to = *from;
    return to->payload.number;
}
```

```click
verifying "a_struct_copy_does_not_keep_the_old_union_member.c";

int32 copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(to->payload.number);
}
```

```expect
fail: `ensures result == old(to->payload.number)` failed
```
