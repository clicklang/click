# A block in a folded instance leaks when a call throws

`f` frees its block only when `may` returns. When `may` throws, the block is
still inside the folded cell.

```c filename=a_block_in_a_folded_instance_leaks_when_a_call_throws.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    may(x);
    free(p);
    return 0;
}
```

```click
resource cell(p: int32*) {
    field v: int32;
    owns *p;
    owns allocation(p, 4);
    fact *p == v;
}

verifying "a_block_in_a_folded_instance_leaks_when_a_call_throws.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    let c = fold(cell(p), { v: 1 });
    outcomes {
        returned => {
            unfold(c);
            step_until(function.exit);
            close();
        }
        threw => { close(); }
    }
}
```

```expect
fail: may still own a live allocation
```
