# An element position shows a byte position

A pointer's own bounds lie in its object.

```c filename=an_element_position_shows_a_byte_position.c
int f(int *p) {
    return 1;
}
```

```click
verifying "an_element_position_shows_a_byte_position.c";

int32 f(int32* p) {
    requires defined(p + 2);
    ensures defined((p as (uint8*)) + 8);
}
```

```expect
pass
```
