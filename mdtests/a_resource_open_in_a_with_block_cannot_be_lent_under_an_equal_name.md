# A resource open in a `with` block cannot be lent under an equal name

`p == q`, so `cell(q)` is the resource whose body the block has open. Lending it
would let `poke` store 9 while the block still knows `p[0] == 7`. An ordinary
resource opened by `with` is held to the same rule as a counted member.

```c filename=a_resource_open_in_a_with_block_cannot_be_lent_under_an_equal_name.c
void poke(int* q) { q[0] = 9; }
int f(int* p, int* q) {
    p[0] = 7;
    poke(q);
    return p[0];
}
```

```click
resource cell(p: int32*) { owns p[0..1]; }
resource wrap(p: int32*) { owns cell(p); }
verifying "a_resource_open_in_a_with_block_cannot_be_lent_under_an_equal_name.c";
void poke(int32* q) { owns cell(q); }
int32 f(int32* p, int32* q) {
    owns cell(p);
    requires p == q;
    ensures result == 7;
} by {
    with(cell(p)) { step(); step(); have p[0] == 7; }
    have p[0] == 7;
    step();
    close();
}
```

```expect
fail: population body is open
```
