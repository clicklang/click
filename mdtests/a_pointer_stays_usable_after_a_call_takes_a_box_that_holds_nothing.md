# A pointer stays usable after a call takes a box that holds nothing

`k` is zero, so the box `op` takes owns neither the cell nor the block `p` points to.
The call cannot have freed the block.

```c filename=t.c
struct box { int *cell; };
void op(struct box *b, int k);
int f(struct box *b, int k) {
    int *p = b->cell;
    op(b, k);
    return p == 0;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*, k: int32) {
    if k != 0 {
        owns b->cell;
        owns b->cell[0..1];
        owns allocation(b->cell, 4);
    }
}

extern void op(struct box* b, int32 k) {
    requires k == 0;
    consumes held_box(b, k);
}

int32 f(struct box* b, int32 k) {
    requires k == 0;
    owns b->cell;
    consumes held_box(b, k);
    ensures 0 == 0;
}
```

```expect
pass
```
