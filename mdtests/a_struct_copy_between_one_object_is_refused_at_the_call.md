# A struct copy that owns both objects cannot be called with one

`copied` owns `from` and `to` separately. A caller with one object cannot give it
for both.

```c filename=a_struct_copy_between_one_object_is_refused_at_the_call.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

void copied(struct packet *from, struct packet *to) {
    *to = *from;
}

void one_object(struct packet *only) {
    copied(only, only);
}
```

```click
verifying "a_struct_copy_between_one_object_is_refused_at_the_call.c";

void copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
}

void one_object(struct packet *only) {
    owns only->tag;
    owns only->payload.number;
}
```

```expect
fail: overlapping owned memory resource facts
```
