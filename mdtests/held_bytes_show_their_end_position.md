# Held bytes show their end position

The end of a held range is a position of its object.

```c filename=held_bytes_show_their_end_position.c
int f(int *p) {
    return 1;
}
```

```click
verifying "held_bytes_show_their_end_position.c";

int32 f(int32* p) {
    owns (p as (uint8*))[0..8];
    ensures defined((p as (uint8*)) + 8);
}
```

```expect
pass
```
