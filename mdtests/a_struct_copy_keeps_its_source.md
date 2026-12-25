# A struct copy keeps its source

`*to = *from` writes only `to`, which the function owns apart from `from`. The
source keeps its tag and its union member, whichever comes first in the struct.

```c filename=a_struct_copy_keeps_its_source.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };
struct trailer { union payload payload; int32 tag; };

int32 source_tag(struct packet *from, struct packet *to) {
    *to = *from;
    return from->tag;
}

int32 source_member(struct packet *from, struct packet *to) {
    *to = *from;
    return from->payload.number;
}

int32 source_tag_after_union(struct trailer *from, struct trailer *to) {
    *to = *from;
    return from->tag;
}

int32 source_member_before_tag(struct trailer *from, struct trailer *to) {
    *to = *from;
    return from->payload.number;
}
```

```click
verifying "a_struct_copy_keeps_its_source.c";

int32 source_tag(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(from->tag);
}

int32 source_member(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(from->payload.number);
}

int32 source_tag_after_union(struct trailer *from, struct trailer *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(from->tag);
}

int32 source_member_before_tag(struct trailer *from, struct trailer *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    ensures result == old(from->payload.number);
}
```

```expect
pass
```
