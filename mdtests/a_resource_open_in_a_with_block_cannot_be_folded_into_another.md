# A resource open in a `with` block cannot be folded into another resource

The block has `cell(p)` open and knows `*p == 5`. Folding `cell(p)` into `wrap`
would lend the cell to `g`, which stores 0, and `h` would be proved to return 5.

```c filename=a_resource_open_in_a_with_block_cannot_be_folded_into_another.c
void g(int *p) { *p = 0; }
int h(int *p) { *p = 5; g(p); return *p; }
```

```click
resource cell(p: int32*) { owns *p; fact *p == 0; }
resource wrap(p: int32*) { owns cell(p); }
verifying "a_resource_open_in_a_with_block_cannot_be_folded_into_another.c";
void g(int32* p) { owns wrap(p); } by { unfold(wrap(p)); unfold(cell(p)); step(); fold(cell(p)); fold(wrap(p)); step_until(function.exit); close(); }
int32 h(int32* p) { owns cell(p); ensures result == 5; } by {
    with(cell(p)) { step(); fold(wrap(p)); step(); unfold(wrap(p)); step_until(function.exit); }
    close();
}
```

```expect
fail: population body is open
```
