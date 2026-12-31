# A byte position shows those before it

The pointer and byte 8 are in one object, so every byte between is.

```c filename=a_byte_position_shows_those_before_it.c
int f(int *p) {
    return 1;
}
```

```click
verifying "a_byte_position_shows_those_before_it.c";

int32 f(int32* p) {
    requires defined((p as (uint8*)) + 8);
    ensures defined((p as (uint8*)) + 4);
}
```

```expect
pass
```
