# Zero-initializing a struct with a union is refused

A brace initializer that omits a union member must zero it, which is not
supported. The error names the construct.

```c filename=zero_initializing_a_struct_with_a_union_is_refused.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 tag_only(void) {
    struct packet packet = {0};
    return packet.tag;
}
```

```click
verifying "zero_initializing_a_struct_with_a_union_is_refused.c";

int32 tag_only() {
    ensures result == 0;
}
```

```expect
fail: a struct with a union member cannot be zero-initialized in this slice
```
