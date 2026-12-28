# An entry range is not the range of a field a call may have changed

`touch` does not promise the field back unchanged, so the entry view does not
cover what `b->content` reaches afterwards.

```c filename=entry_field_changed.c
struct buf { int *content; };
void touch(struct buf *b) { }
void set(int *p) { *p = 0; }
int run(struct buf *b, int *q) {
    touch(b);
    set(q);
    return b->content[0];
}
```

```click
verifying "entry_field_changed.c";
void touch(struct buf* b) { owns b->content; } by { step(); }
void set(int32* p) { owns p[0..1]; } by { step(); }
int32 run(struct buf* b, int32* q) {
    owns b->content; owns q[0..1]; views b->content[0..4];
    ensures result == old(b->content[0]);
} by { step(); step(); step(); }
```

```expect
fail: missing resource fact `views b->content[0..1]`
```
