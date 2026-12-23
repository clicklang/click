# A `with` block over a view may lend other resources

`f` only views `cell(p)`, so the block leaves no owned `cell(p)` behind that a
call could take. Lending the unrelated `box(q)` inside the block is accepted. An
owned resource open in a block cannot itself be lent:
`mdtests/a_resource_open_in_a_with_block_cannot_be_lent_under_an_equal_name.md`.

```c filename=a_with_block_over_a_view_may_lend_other_resources.c
void set(int *q) { *q = 1; }
int f(int *p, int *q) { set(q); return *p; }
```

```click
resource cell(p: int32*) { owns *p; fact *p == 0; }
resource box(q: int32*) { owns *q; }
verifying "a_with_block_over_a_view_may_lend_other_resources.c";
void set(int32* q) { owns box(q); } by { unfold(box(q)); step(); fold(box(q)); step_until(function.exit); close(); }
int32 f(int32* p, int32* q) { views cell(p); owns box(q); ensures result == 0; } by {
    with(cell(p)) { step(); step_until(function.exit); }
    close();
}
```

```expect
pass
```
