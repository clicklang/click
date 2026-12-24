# A guarded block nobody looks at is leaked

`drop` consumes a slot without deciding whether it is full. When `full` is 1,
the block is leaked.

```c filename=a_guarded_block_nobody_looks_at_is_leaked.c
void drop(int32* p, int32 full) { }
```

```click
resource slot(p: int32*, full: int32) {
    if full == 1 {
        owns *p;
        owns allocation(p, 4);
    }
}

verifying "a_guarded_block_nobody_looks_at_is_leaked.c";

void drop(int32* p, int32 full) {
    consumes slot(p, full);
}
```

```expect
fail: may still own a live allocation
```
