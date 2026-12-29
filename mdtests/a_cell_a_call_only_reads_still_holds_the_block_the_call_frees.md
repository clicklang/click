# A cell a call only reads still holds the block the call frees

`drop` may read `slot[0]` but not change it, so after the call it still holds the
freed `block`. Comparing it with null is undefined.

```c filename=t.c
void drop(int **slot, int *block);

int main_like(int **slot, int *block)
{
    drop(slot, block);
    return slot[0] == 0;
}
```

```click
verifying "t.c";

extern void drop(int32** slot, int32* block) {
    views slot[0..1];
    consumes block[0..4];
    consumes allocation(block, 16);
}

int32 main_like(int32** slot, int32* block) {
    owns slot[0..1];
    consumes block[0..4];
    consumes allocation(block, 16);
    requires block != 0;
    requires slot[0] == block;
}
```

```expect
fail: use of a pointer into a freed allocation
```
