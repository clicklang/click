# An `allocates` contract states its block's alignment

An allocator that promises aligned storage says so with
`ensures aligned(result, n)`, and its caller relies on it.

```c filename=an_allocates_contract_states_its_alignment.c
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
verifying "an_allocates_contract_states_its_alignment.c";

extern uint8* pool_take() {
    allocates(result, 24);
    produces uninitialized(result[0..24]);
    ensures result != 0;
    ensures aligned(result, 8);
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
pass
```
