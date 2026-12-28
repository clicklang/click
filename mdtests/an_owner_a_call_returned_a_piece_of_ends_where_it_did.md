# An owner a call returned a piece of ends where it did

`o[10]` is past the end of the ten bytes, before and after the call.

```c filename=an_owner_a_call_returned_a_piece_of_ends_where_it_did.c
void touch(unsigned char *p);
void last(const unsigned char *p);

void view_past_the_end(unsigned char *o) {
    touch(o + 5);
    last(o);
}
```

```click
verifying "an_owner_a_call_returned_a_piece_of_ends_where_it_did.c";

extern void touch(uint8* p) { owns *p; }
extern void last(const uint8* p) { views p[9u64..11u64]; }

void view_past_the_end(uint8* o) {
    owns o[0..10];
}
```

```expect
fail: cannot supply `views o[9u64..11u64]` at this call
```
