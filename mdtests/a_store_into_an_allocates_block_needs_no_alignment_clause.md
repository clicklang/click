# A store into an `allocates` block needs no alignment clause

The contract hands over the storage for one `int64`, and that is what the store
asks for. Only a claim about the address needs `aligned` in the contract.

```c filename=a_store_into_an_allocates_block_needs_no_alignment_clause.c
#include <stdint.h>

int64_t *new_counter(void);
void free_counter(int64_t *p);

int64_t count(void)
{
	int64_t *p = new_counter();
	int64_t n;

	*p = 7;
	n = *p;
	free_counter(p);
	return n;
}
```

```click
verifying "a_store_into_an_allocates_block_needs_no_alignment_clause.c";

extern int64* new_counter() {
    allocates(result, 8);
    produces uninitialized(result[0..1]);
    ensures result != 0;
}

extern void free_counter(int64* p) {
    consumes allocation(p, 8);
    consumes *p;
}

int64 count() {
    ensures result == 7;
}
```

```expect
pass
```
