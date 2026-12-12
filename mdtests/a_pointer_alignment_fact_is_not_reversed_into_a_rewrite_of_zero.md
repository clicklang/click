# A pointer alignment fact is not reversed into a rewrite of zero

Owning a struct of 64-bit words holds the alignment fact
`(address(s) & 7u64) == 0u64`. That fact is one atom with no written
orientation: `0u64 == ...` and `... == 0u64` lower to the same term. The
rewrite search therefore does not offer its reverse, a `rewrite(0u64, ...)`
that would replace the literal zero in the claim below by the masked address:
written in an expansion, that step lowers back to the atom, whose source does
not occur in the goal, so the expanded proof would not verify.

```c filename=seed.c
#include <stdint.h>
struct seed { uint64_t state; uint64_t inc; };
void seed_advance(struct seed* s) {
    s->state = s->state * 6364136223846793005ULL + s->inc;
}
void seed_reset(struct seed* s, uint64_t start, uint64_t seq) {
    s->state = 0u;
    s->inc = (seq << 1u) | 1u;
    seed_advance(s);
    s->state += start;
    seed_advance(s);
}
```

```click
import click::integer;

verifying "seed.c";

void seed_advance(struct seed* s) {
    owns *s;
    ensures s->state == old(integer::uint64_wrapping_add(integer::uint64_wrapping_mul(s->state, 6364136223846793005u64), s->inc));
    ensures s->inc == old(s->inc);
}

void seed_reset(struct seed* s, uint64 start, uint64 seq) {
    owns *s;
    ensures s->inc == ((seq << 1u64) | 1u64);
    ensures s->state == integer::uint64_wrapping_add(integer::uint64_wrapping_mul(integer::uint64_wrapping_add(integer::uint64_wrapping_add(integer::uint64_wrapping_mul(0u64, 6364136223846793005u64), ((seq << 1u64) | 1u64)), start), 6364136223846793005u64), ((seq << 1u64) | 1u64));
}
```

```expect
pass
```
