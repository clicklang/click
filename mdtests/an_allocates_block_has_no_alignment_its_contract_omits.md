# An `allocates` block has no alignment its contract does not state

`allocates(result, n)` says that the block is new. It does not say that
`malloc` made it, so the address has none of `malloc`'s 16-byte alignment: a
pool that hands out 24 bytes from a byte array satisfies `pool_take` and may
return an odd address. `an_allocates_contract_states_its_alignment.md` is the
same program with the alignment stated.

```c filename=an_allocates_block_has_no_alignment_its_contract_omits.c
#include <stdint.h>
typedef unsigned char u8;

u8 *pool_take(void);
void pool_give(u8 *p);

int low_bits_are_clear(void)
{
	u8 *p = pool_take();
	int clear = ((uintptr_t)p & 7) == 0;

	pool_give(p);
	return clear;
}
```

```click
verifying "an_allocates_block_has_no_alignment_its_contract_omits.c";

extern uint8* pool_take() {
    allocates(result, 24);
    produces uninitialized(result[0..24]);
    ensures result != 0;
}

extern void pool_give(uint8* p) {
    consumes allocation(p, 24);
    consumes uninitialized(p[0..24]);
}

int32 low_bits_are_clear() {
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```
