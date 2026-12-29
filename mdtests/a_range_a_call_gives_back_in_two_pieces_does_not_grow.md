# A range a call gives back in two pieces does not grow

The caller held `a[1..4]` and holds it again after the call. `a[4]` is still
not its own, by either name.

```c filename=a_range_a_call_gives_back_in_two_pieces_does_not_grow.c
void cut(unsigned char *cells);

int past_the_end(unsigned char *a, unsigned char *d) {
    cut(d + 1);
    return a[4];
}
```

```click
verifying "a_range_a_call_gives_back_in_two_pieces_does_not_grow.c";

extern void cut(uint8 *cells) {
    consumes cells[0..3];
    produces cells[0..1];
    produces cells[1..3];
}

int32 past_the_end(uint8 *a, uint8 *d) {
    requires d == a;
    consumes a[1..4];
}
```

```expect
fail: missing resource fact `views a[4]`
```
