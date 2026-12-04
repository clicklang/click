# A released block leaves a fresh cell's value

`replace` makes a new cell holding `x`, then releases the caller's old cell
through `*o`. `release` consumes the old cell and its allocation and produces
nothing, so the old block is freed and none of it returns to the caller. The
new cell is a different block, so `*n` still reads `x` after the release, as
`Box::drop` of a replaced box leaves the new box's value
(`design/charon-trial/borrowed-boxes`).

A caller cannot read a block it handed over and that was freed; every cell it
can still read is outside what it gave the callee. So a call that consumes a
block's allocation and produces nothing writes no cell the caller can see,
whatever pointer named the block: here one read from the caller's `*o`.

```c filename=released_block.c
#include <stdint.h>
int32_t* make(int32_t x);
void release(int32_t* p);
void replace(int32_t** o, int32_t x) {
    int32_t* n = make(x);
    release(*o);
    *o = n;
}
```

```click
verifying "released_block.c";
extern int32* make(int32 x) {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
    ensures *result == x;
}
extern void release(int32* p) {
    consumes allocation(p, 4);
    consumes uninitialized(*p);
}
void replace(int32** o, int32 x) {
    owns *o;
    consumes allocation(*o, 4);
    consumes **o;
    produces allocation(*o, 4);
    produces **o;
    ensures **o == x;
}
```

```expect
pass
```
