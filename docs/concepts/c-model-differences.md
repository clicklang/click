# C model differences

This page compares C11, GCC, Clang, and Click where the distinction affects
a proof. A Click refusal can cover valid C. An observed result for undefined
behavior gives no guarantee, even for the same compiler and flags.

## Adjacent arrays

Suppose two separate one-element arrays `a` and `b` happen to be adjacent,
with `b` second. The pointer `a + 1` can compare equal to `b` and have the
same bytes. Only the latter designates the element of `b`. **Comparing the
pointers leaves both unchanged.** Copying the complete representation of
the second pointer into the first pointer variable replaces its value.

The tables use [C11 draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).
Compiler results are from x86-64 Linux at `-O2 -std=gnu11 -fno-strict-aliasing`.
GCC also uses `-fno-toplevel-reorder` in the first probe to keep `a` first.
Both binaries placed `b` exactly four bytes after `a`. The probe only
compares pointers and never dereferences either one.

| Case | C11 | GCC 14.2 | Clang 19.1.7 | Click |
| --- | --- | --- | --- | --- |
| Compare `a + 1 == b` with both definitions visible | True for this placement (§6.5.9p6). | **False** | **True** | Refuses to decide placement-dependent comparisons. |
| Compare the same addresses as bytes in a separate function | `memcmp` compares unsigned characters (§7.24.4.1). | Equal | Equal | Pointer bytes are opaque. |

### Reproduce the comparison

Run in an empty directory. Check the symbol addresses with `nm` before
interpreting the result. The standard leaves the array placement unspecified.

```console
cat > adjacent.c <<'END'
#include <stdio.h>
#include <string.h>
int a[1], b[1];
__attribute__((noinline)) int same(int *p, int *q) {
    return memcmp(&p, &q, sizeof p) == 0;
}
int main(void) {
    printf("bytes=%d comparison=%d\n", same(a + 1, b), a + 1 == b);
}
END
gcc -O2 -std=gnu11 -fno-strict-aliasing -fno-toplevel-reorder adjacent.c -o adjacent
./adjacent
nm -n adjacent | grep -E ' B (a|b)$'
clang -O2 -std=gnu11 -fno-strict-aliasing adjacent.c -o adjacent
./adjacent
nm -n adjacent | grep -E ' B (a|b)$'
```

GCC printed `bytes=1 comparison=0` at `-O2` and `-O3`, and
`bytes=1 comparison=1` at `-O0`. Clang printed `bytes=1 comparison=1` at
all three levels. With the arrays defined in a separate translation unit
below, GCC also returned true at all three levels. Source visibility matters
even when the final layout is the same.

## Copying versus comparing a pointer

The copy cases start with `p = a` and `q = b`. A result of 2 means the
store through the copied pointer was visible through `q` in this probe.

| Case | C11 | GCC 14.2 | Clang 19.1.7 | Click |
| --- | --- | --- | --- | --- |
| Compare `a + 1 == b` with external arrays | True for this placement (§6.5.9p6). Placement is unspecified. | True | True | Refuses to decide adjacency of distinct complete objects. |
| Compare pointer representations with `memcmp` | Compares unsigned characters (§7.24.4.1). | Equal | Equal | Individual pointer bytes are opaque. Address equality grants no bounds. |
| Store through `a + 1` after the bytes matched (mode 0) | Undefined (§6.5.6p8). | Returned 1, stored 2 | Returned 1, stored 2 | Refuses the one-past store. |
| Copy `q` into `p` with `memcpy` (mode 1) | Copies the object representation (§6.2.6.1p4, §7.24.2.1). | 2 | 2 | Preserves the pointer; the proof applies `bytes::decode_pointer`. |
| Copy each `unsigned char` directly (mode 2) | Character access and representation copying are supported (§6.5p6–7, §6.2.6.1p4). | 2 | 2 | Verifies the initialized byte loop. A numeric read of a pointer byte still fails. |
| Copy with `s[i] ^ 0` (mode 3) | Preserves the number (§6.5.11). C11 gives no explicit provenance rule for XOR. | 2 | 2 | No representation proof for XOR. |
| Skip stores where bytes already match (mode 4) | Equal final byte values alone do not specify how to combine pointer origins. | 2 | 2 | No representation proof for a skipped store. |

Click's column describes the relevant operations in isolation. See the
regressions for [adjacency](https://github.com/clicklang/click/blob/master/mdtests/a_one_past_the_end_pointer_is_not_compared_with_another_object.md),
[access after comparison](https://github.com/clicklang/click/blob/master/mdtests/address_equality_does_not_grant_access_to_a_one_past_pointer.md),
[one-past stores](https://github.com/clicklang/click/blob/master/mdtests/a_store_one_past_an_owned_global_array_is_refused.md),
[complete copies](https://github.com/clicklang/click/blob/master/mdtests/memcpy_record_pointer_parameter.md),
[handwritten copies](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md)
and [pointer byte reads](https://github.com/clicklang/click/blob/master/mdtests/byte_representation_pointer_bytes_refused.md).

### Why byte equality alone cannot restore a pointer

In [the byte library](https://github.com/clicklang/click/blob/master/library/bytes.click),
`bytes::equal` compares corresponding `uint8` values. The predicate says
nothing about how the values arrived. When the [C contracts](https://github.com/clicklang/click/blob/master/library/c/string.interface.click)
permit a `memcmp` call, a zero result implies that same predicate through
`bytes::comparison`. If a verifier exposed pointer bytes to ordinary comparison
and used that predicate alone to transfer bounds, mode 0 could acquire the
bounds of `b` without writing to `p`.

Hiding the numeric values does not fix this implication. A proof can learn
that two unknown bytes are equal without learning either number. Conversely,
two bytes copied from different pointers can both be zero. Treating them as
unequal because their origins differ would give the wrong answer for a
numeric comparison.

The `representation` postcondition states more: the two ranges hold
[the same bytes](../internals/byte-representation.md#snapshots-and-copies),
pointer origins included, and each was written where the other was. The laws in
`click::bytes` read a typed value back from it. This also covers padding that has
no readable byte value. A copied pointer still needs a live target and access
permission under the [memory model](memory-model.md).

### Reproduce the observations

Run in an empty directory. The separate object file fixes the array layout
for both compilers on the tested system. Check for `bytes=1 comparison=1`
in mode 1 before interpreting the adjacency case. Mode 0 deliberately executes
undefined behavior when the bytes match. The other modes don't dereference
the one-past pointer.

```console
cat > arrays.c <<'END'
int a[1], b[1];
END
cat > probe.c <<'END'
#include <stdio.h>
#include <string.h>
extern int a[1], b[1];
__attribute__((noinline)) int same(int *p, int *q) {
    return memcmp(&p, &q, sizeof p) == 0;
}
__attribute__((noinline)) int test(void) {
    int *p = a, *q = b;
    unsigned char *d = (unsigned char *)&p, *s = (unsigned char *)&q;
#if MODE == 0
    p = a + 1;
    if (!same(p, q)) return -1;
#elif MODE == 1
    memcpy(d, s, sizeof p);
#elif MODE == 2
    for (size_t i = 0; i < sizeof p; i++) d[i] = s[i];
#elif MODE == 3
    for (size_t i = 0; i < sizeof p; i++) d[i] = s[i] ^ 0;
#elif MODE == 4
    for (size_t i = 0; i < sizeof p; i++) if (d[i] != s[i]) d[i] = s[i];
#endif
    *q = 1;
    *p = 2;
    return *q;
}
int main(void) {
    printf("bytes=%d comparison=%d\n", same(a + 1, b), a + 1 == b);
    int r = test();
    printf("return=%d stored=%d\n", r, b[0]);
}
END
gcc -fno-toplevel-reorder -c arrays.c
for cc in gcc clang; do
    for o in 0 2 3; do
        for m in 1 2 3 4 0; do
            echo "$cc -O$o mode $m"
            "$cc" -std=gnu11 -O"$o" -fno-strict-aliasing -DMODE="$m" probe.c arrays.o -o probe && ./probe
        done
    done
done
```

Both compilers returned 2 and stored 2 in modes 1–4 at all three levels.
Mode 0 returned 2 at `-O0` and 1 at `-O2` and `-O3`, with 2 in memory each
time. The optimized result illustrates why a verifier must reject the store
even when the addresses match.

## Pointers to a freed block

C11 makes the value of every pointer to a block indeterminate once the block is
freed (§6.2.4p2), and lists each use of such a value as undefined (Annex J.2).
GCC and Clang keep the number the pointer had. Click follows the compilers: the
value stays an ordinary one, and only what the compilers do not define is refused.
Results are from x86-64 Linux at `-O0` to `-O3` with `-std=gnu11
-fno-strict-aliasing`, all four levels alike. `p` points to a freed block of four
`int`s.

| Case | C11 | GCC 13.3 | Clang 18.1 | Click |
| --- | --- | --- | --- | --- |
| Test `p` for null (mode 1) | Undefined | Not null | Not null | Allowed. `p` is null or not as before the `free`. |
| Compare `p` with a copy of it (mode 2) | Undefined | Equal | Equal | Allowed, equal. |
| Order `p` and `p + 4` (mode 3) | Undefined | As before the `free` | As before the `free` | Allowed, as before the `free`. |
| Subtract, or add to `p` (mode 4) | Undefined | As before the `free` | As before the `free` | As before the `free`, where Click still knows the bounds. |
| Convert `p` to an integer (mode 5) | Undefined | The same integer | The same integer | Allowed, the same integer. |

Only a comparison with a pointer to another block is different, because that block may
have the freed one's address: see [Reused addresses](#reused-addresses).

A pointer to a local whose lifetime has ended does not keep its value: GCC returns null
for `return &x;`. Its uses stay refused
([Pointers to an ended local](undefined-behavior.md#pointers-to-an-ended-local)).

### Reproduce the freed-pointer results

```console
cat > freed.c <<'END'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int *p = malloc(16);
    if (p == 0) return 0;
    int *copy = p;
    uintptr_t before = (uintptr_t)p;
#if MODE == 1      /* null */
    free(p);
    printf("%d %d\n", p == 0, !p);
#elif MODE == 2    /* copy */
    free(p);
    printf("%d\n", copy == p);
#elif MODE == 3    /* order */
    int *end = p + 4;
    free(p);
    printf("%d %d\n", p < end, p <= copy);
#elif MODE == 4    /* arithmetic */
    int *end = p + 4;
    free(p);
    printf("%td %d\n", end - p, p + 4 == end);
#elif MODE == 5    /* integer */
    free(p);
    printf("%d\n", (uintptr_t)p == before);
#endif
}
END
for cc in gcc clang; do
    for o in 0 1 2 3; do
        for m in 1 2 3 4 5; do
            echo "$cc -O$o mode $m"
            "$cc" -std=gnu11 -O"$o" -fno-strict-aliasing -w -DMODE="$m" freed.c -o freed && ./freed
        done
    done
done
```

## Reused addresses

`malloc` may return the address that an earlier `free` gave up. The old pointer and the
new one then have equal bytes, but both compilers know they come from different
blocks, and may use that to answer a comparison or to reorder the accesses it
guards. C11 makes the old pointer's value indeterminate (§6.2.4p2), and gives no rule
for an integer that was made from it before the `free`.

In the program below `t` is `q` whenever the comparison is true, so the store
through `t` should be visible through `q` and the result should be 7. The program never
loads or stores through the old pointer. It checks at run time that the two
addresses are equal. Results are from x86-64 Linux, `-std=gnu11 -fno-strict-aliasing`.

| Case | Test | GCC 13.3 at `-O2`, `-O3` | Clang 18.1 at `-O2`, `-O3` | Click |
| --- | --- | --- | --- | --- |
| 0 | `s == q`, with `s` a copy of the old pointer | **1** | **1** | Refused unless `s` is live, null or the same pointer. |
| 1 | `u == v`, the addresses as integers | **1** | **1** | Refused |
| 2 | `v - u == 0` | **1** | **1** | Refused |
| 3 | `u <= v && v <= u` | **1** | 7 | Refused |
| 4 | `u + 1 == v + 1` | **1** | **1** | Refused |
| 5 | The same with the low two bits masked off | 7 | 7 | Refused, by the same rule as cases 1–4. |

Both returned 7 for every case at `-O0` and `-O1`.

Click therefore requires every `==` and `!=` between two pointers to be shown
independent of a reused address, and the same of integers made from pointers
([Comparing two pointers](undefined-behavior.md#comparing-two-pointers)). Fixtures:
[a pointer parameter](https://github.com/clicklang/click/blob/master/mdtests/a_pointer_parameter_not_shown_live_is_not_compared.md),
[integers](https://github.com/clicklang/click/blob/master/mdtests/an_integer_of_a_freed_block_is_not_compared_with_a_new_block.md),
[a difference](https://github.com/clicklang/click/blob/master/mdtests/a_difference_of_a_freed_and_a_new_blocks_integers_is_refused.md),
[an ordering](https://github.com/clicklang/click/blob/master/mdtests/integers_of_a_freed_and_a_new_block_are_not_ordered.md)
and [displaced integers](https://github.com/clicklang/click/blob/master/mdtests/shifted_integers_of_a_freed_and_a_new_block_are_not_compared.md).

### The end of an array

No `free` is needed. A pointer one past the end of one array may have the address of
another, and is not accepted as live. Below, `a` and `b` are adjacent, `n` is 4 and
`m` is 0, so `p` and `q` have one address and the result should be 7:

<!-- verified-example: mdtests/the_end_of_an_array_is_not_compared_with_another_array.md -->
```c
int f(int *a, int n, int *b, int m) {
    int *p = a + n;
    int *q = b + m;
    b[0] = 5;
    if (p == q) {
        *q = 7;
        return b[0];
    }
    return 7;
}
```

Clang 18.1 at `-O2` and `-O3` returns **5** when `f` is inlined into a caller that
passes two static arrays. So it does when the test is
`(uintptr_t)p == (uintptr_t)q`, or `<=` both ways. It returns 7 at `-O0` and `-O1`.
GCC 13.3 returned 7 for these three tests from `-O0` to `-O3`, run with the two arrays
adjacent, but it makes the same mistake in [others](#a-known-gap-an-integer-from-elsewhere). Click refuses all three:
[pointers](https://github.com/clicklang/click/blob/master/mdtests/the_end_of_an_array_is_not_compared_with_another_array.md),
[integers](https://github.com/clicklang/click/blob/master/mdtests/the_end_of_an_array_as_an_integer_is_not_compared_with_another_array.md)
and [an ordering](https://github.com/clicklang/click/blob/master/mdtests/the_end_of_an_array_as_an_integer_is_not_ordered_with_another_array.md).
To reproduce it, put `f` in `t.c` and run this in the same directory:

```console
cat > main.c <<'END'
#include <stdio.h>
#include <stdlib.h>
#include "t.c"
int main(int argc, char **argv) {
    static int s[4], t[4];
    int n = atoi(argv[1]), m = atoi(argv[2]);
    if (s + 4 == t) printf("%d\n", f(s, n, t, m));
    else printf("%d\n", f(t, n, s, m));
}
END
clang -std=gnu11 -O2 -fno-strict-aliasing main.c -o main && ./main 4 0
```

### A known gap: an integer from elsewhere

Click sees that an integer came from a pointer only where the expression shows the
conversion. An integer that is a parameter, a call's result or a loaded value does not
show it, so comparing one with a pointer's address owes only that this pointer is null or
live. That is not enough, and **Click can prove a false result**: GCC 13.3 at `-O2` and
`-O3` returns a wrong value for a verified program that passes the end of one array as a
`uintptr_t` to a function that compares it with the address of another array. Passing the
integer of a freed block to a function that allocates the next one fails in the same way.

### Reproduce the reuse

Run in an empty directory. A result of -2 means that the allocator did not reuse the
address, so the case was not tested.

```console
cat > reuse.c <<'END'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define OLD p
#if CASE == 0
#undef OLD
#define OLD s
#define SAME (s == q)
#elif CASE == 1
#define SAME (u == v)
#elif CASE == 2
#define SAME (v - u == 0)
#elif CASE == 3
#define SAME (u <= v && v <= u)
#elif CASE == 4
#define SAME (u + 1 == v + 1)
#elif CASE == 5
#define SAME ((u & ~(uintptr_t)3) == (v & ~(uintptr_t)3))
#endif
__attribute__((noinline)) int f(int *p, int *s) {
    uintptr_t u = (uintptr_t)p;
    free(p);
    int *q = malloc(4);
    if (!q) return -1;
    uintptr_t v = (uintptr_t)q;
    volatile uintptr_t x = u, y = v;
    if (x != y) return -2;
    int *t = OLD;
    if (SAME) t = q;
    *q = 1;
    if (SAME) *t = 7; else *q = 7;
    int r = *q;
    free(q);
    return r;
}
int main(void) { int *p = malloc(4); printf("%d ", f(p, p)); }
END
for cc in gcc clang; do
    for o in 0 1 2 3; do
        for c in 0 1 2 3 4 5; do
            "$cc" -w -std=gnu11 -O"$o" -fno-strict-aliasing -DCASE="$c" reuse.c -o reuse
            echo "$cc -O$o case $c: $(./reuse)"
        done
    done
done
```

## Recording another difference

Record the smallest operation that distinguishes the models, the C edition
and clause, and separate observations for each compiler with version, target
and flags. Include a reproducer and link the Click fixture that establishes
the current rule. Mark untested cases explicitly. Keep proposed changes
separate from observed behavior.
