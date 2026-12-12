# A proof `if` interface names a block local its arms declared

The cases of a proof `if` rejoin where both arms stand, not after a C
statement. When the arms step into a block, such as the statement expression
of Linux's `do_div`, the block's locals are in scope where they rejoin, so
the `ensuring` facts can name them. `string_get_size` splits on the divisor
read by `do_div(blk_size, divisor[units_base])` and keeps
`1000 <= __base <= 1024` across the join, then names `__base` in a `have`
and at a recorded state.

The interface was elaborated in the scope where the split starts, before the
arms declare `__base`, so it was refused as an unbound variable. A C branch
still elaborates its interface where the branch starts: its arms' locals have
left scope at its join. A name nothing binds is still refused
(`a_proof_if_ensuring_refuses_a_name_nothing_binds.md`).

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
        fact 1000u32 <= __base;
        fact __base <= 1024u32;
    } then {
        step();
    } else {
        step();
    }
    have __base as uint64 != 0u64 by { deduce(1000u32 <= __base); }
    mark div;
    have at(div, __base) == divisor;
    have at(region(2).entry, __base) == divisor;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
