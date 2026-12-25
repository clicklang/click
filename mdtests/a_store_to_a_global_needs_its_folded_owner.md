# A store to a global needs the owner a fold took

A contract that owns `g` holds one right to write it. Folding moves that right
into `cell(&g)`, so the store of 7 is refused rather than contradicting the
folded fact.

```c filename=a_store_to_a_global_needs_its_folded_owner.c
int g;
int use(void) { g = 0; g = 7; return 0; }
```

```click
verifying "a_store_to_a_global_needs_its_folded_owner.c";

resource cell(p: int32*) { owns *p; fact *p == 0; }

int32 use() { owns g; ensures false; } by {
    step(); fold(cell(&g)); step(); unfold(cell(&g)); close();
}
```

```expect
fail: missing resource fact `owns g[0..1]`
```
