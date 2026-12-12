# A proof `if` interface refuses a name nothing binds

The `ensuring` facts of a proof `if` are elaborated with the C names in
scope where its arms rejoin (`a_proof_if_ensuring_names_a_macro_block_local.md`).
A name that nothing there binds or declares, `__bse` here, is still refused as
unbound, with the interface it was written in.

```c filename=do_div.c
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;

/* include/asm-generic/div64.h, BITS_PER_LONG == 64 */
# define do_div(n,base) ({					\
	uint32_t __base = (base);				\
	uint32_t __rem;						\
	__rem = ((uint64_t)(n)) % __base;			\
	(n) = ((uint64_t)(n)) / __base;				\
	__rem;							\
 })

unsigned long reduce(unsigned long blk_size, unsigned int divisor)
{
	do_div(blk_size, divisor);
	return blk_size;
}
```

```click
verifying "do_div.c";

uint64 reduce(uint64 blk_size, uint32 divisor) {
    requires 1000u32 <= divisor and divisor <= 1024u32;
    ensures true;
} by {
    step();
    if divisor == 1000u32 ensuring {
        fact 1000u32 <= __bse;
    } then {
        step();
    } else {
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not lower `branch ensuring` fact: unbound variable `__bse`
```
