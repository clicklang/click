# A struct copy to a borrowed target is refused

`views` lets the function read `to`, not write it.

```c filename=a_struct_copy_to_a_borrowed_target_is_refused.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

void copied(struct packet *from, struct packet *to) {
    *to = *from;
}
```

```click
verifying "a_struct_copy_to_a_borrowed_target_is_refused.c";

void copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    views to->tag;
    views to->payload.number;
}
```

```expect
fail: missing resource fact `owns to->tag`
```
