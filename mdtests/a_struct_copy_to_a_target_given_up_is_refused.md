# A struct copy to a target given up is refused

The call to `release` takes ownership of `to`. The copy after it has nothing to
write with.

```c filename=a_struct_copy_to_a_target_given_up_is_refused.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

void release(struct packet *gone);

void copied(struct packet *from, struct packet *to) {
    release(to);
    *to = *from;
}
```

```click
verifying "a_struct_copy_to_a_target_given_up_is_refused.c";

extern void release(struct packet *gone) {
    consumes gone->tag;
    consumes gone->payload.number;
}

void copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    consumes to->tag;
    consumes to->payload.number;
}
```

```expect
fail: missing resource fact `owns to->tag`
```
