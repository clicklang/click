# A cell a call only reads is usable once it is overwritten

The call frees the block `slot[0]` points to. The caller stores null there before
it reads the cell again.

```c filename=t.c
void drop(int **slot, int *block);

int main_like(int **slot, int *block)
{
    drop(slot, block);
    slot[0] = 0;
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
    ensures result == 1;
}
```

```expect
pass
```
