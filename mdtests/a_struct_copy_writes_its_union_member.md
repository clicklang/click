# A struct copy writes its union member

The copy writes every byte of `to->payload`, so a read of the member gives the
source's value, directly or through a pointer taken before the copy. An object
separate from `to` keeps its value.

```c filename=a_struct_copy_writes_its_union_member.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 copied(struct packet *from, struct packet *to) {
    int32 *member = &to->payload.number;
    *to = *from;
    return *member;
}

int32 unrelated(struct packet *from, struct packet *to, int32 *other) {
    *to = *from;
    return *other;
}
```

```click
verifying "a_struct_copy_writes_its_union_member.c";

int32 copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(from->payload.number);
    ensures to->payload.number == old(from->payload.number);
}

int32 unrelated(struct packet *from, struct packet *to, int32 *other) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    views *other;
    ensures result == old(*other);
}
```

```expect
pass
```
