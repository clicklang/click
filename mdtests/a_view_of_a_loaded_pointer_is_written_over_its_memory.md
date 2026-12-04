# a view of a loaded pointer is written over its memory

A view whose base is a pointer read from memory, such as `out[0]`, can be
written over the memory resource of that pointer. That resource takes any
pointer expression as its base, including the pointer as an earlier state held
it, `old(out[0])` or `at(P, out[0])`. Such a base steps by the pointee of the
indexed element, here `int32`. The element width used to be looked up only for
a name, a field or a cast, so an indexed saved base was refused with "saved
memory base must be a pointer with a known element width". A typed load,
`load<int32*>(out)`, viewed as bytes is the same view, and the precondition
written one way closes the postcondition written the other.

```c filename=a_view_of_a_loaded_pointer_is_written_over_its_memory.c
void keep(int32** out) { }

void keep_bytes(int32** out) { }
```

```click
verifying "a_view_of_a_loaded_pointer_is_written_over_its_memory.c";

void keep(int32** out) {
    owns out[0..1];
    requires viewable(out[0][0..1]);
    ensures viewable(memory(old(out[0])[0..1]));
}

void keep_bytes(int32** out) {
    owns out[0..1];
    requires viewable(memory((load<int32*>(out) as (uint8 *))[0..4]));
    ensures viewable(memory((load<int32*>(out) as (uint8 *))[0..4]));
}
```

```expect
pass
```
