# An entry range reached through a field survives a call that takes the field

`touch` gives `b->content` back with the value it had, so the range the
contract views is still the same one, though the field's current reading is a
new value. The separation of `x` from that range, which `set(&x)` needs, is
stated over the field as it read at function entry.

```c filename=entry_field_range.c
struct buf { const int *content; };
void touch(struct buf *b) { }
void set(int *p) { *p = 0; }
int run(struct buf *b) {
    int x = 0;
    touch(b);
    set(&x);
    return 0;
}
```

```click
verifying "entry_field_range.c";
void touch(struct buf* b) { owns b->content; ensures b->content == old(b->content); } by { step(); }
void set(int32* p) { owns p[0..1]; } by { step(); }
int32 run(struct buf* b) {
    owns b->content; views b->content[0..4];
    ensures result == 0;
} by { step(); step(); step(); step(); }
```

```expect
pass
```
