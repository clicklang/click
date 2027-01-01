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
-fno-strict-aliasing`, all four levels alike unless stated. `p` points to a freed
block of four `int`s, and `q` to a block allocated after the `free`.

| Case | C11 | GCC 13.3 | Clang 18.1 | Click |
| --- | --- | --- | --- | --- |
| Test `p` for null (mode 1) | Undefined | Not null | Not null | Allowed. `p` is null or not as before the `free`. |
| Compare `p` with a copy of it (mode 2) | Undefined | Equal | Equal | Allowed, equal. |
| Order `p` and `p + 4` (mode 3) | Undefined | As before the `free` | As before the `free` | Allowed, as before the `free`. |
| Subtract, or add to `p` (mode 4) | Undefined | As before the `free` | As before the `free` | As before the `free`, where Click still knows the bounds. |
| Convert `p` to an integer (mode 5) | Undefined | The same integer | The same integer | Allowed, the same integer. |
| Compare `p` with `q` (mode 6) | Undefined | Equal if `malloc` reused the block | Equal at `-O0`, unequal above it | Refused, unless the facts decide it. |
| Write through `p` after `p == q` (mode 7) | Undefined | 7 at `-O0`, **1 above it** | 7 | Refuses both the comparison and the write. |

Mode 7 is why the comparison is refused and not only the write. The program never
writes through `p` as it is written: `t` is `q` whenever the two are equal. GCC
replaces `p == q ? q : p` by `p` (pass `phiopt1`), since the two are then the same
number, and drops the store through `t` (pass `dse`), since a pointer to a freed
block cannot reach a live one. `-fno-ssa-phiopt` gives 7 at every level. The same
happens when `q` comes from a caller, when the pointers are compared as integers,
and when a function compares them and is inlined, so Click asks that both pointers
of a comparison be shown live or that one be null. See
[Comparing two pointers](undefined-behavior.md#comparing-two-pointers) for the rule.

A pointer to a local whose lifetime has ended is not such a value: GCC returns null
for `return &x;`. Its uses stay refused.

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
#elif MODE == 6    /* a new allocation at the same address */
    free(p);
    int *q = malloc(16);
    if (q == 0) return 0;
    printf("%d %d\n", (uintptr_t)q == before, p == q);
    free(q);
#elif MODE == 7    /* a write through the old name */
    free(p);
    int *q = malloc(16);
    if (q == 0) return 0;
    *q = 0;
    int *t = p;
    if (p == q) t = q;
    *q = 1;
    if (p == q) *t = 7; else *q = 7;
    printf("%d\n", *q);
    free(q);
#endif
}
END
for cc in gcc clang; do
    for o in 0 1 2 3; do
        for m in 1 2 3 4 5 6 7; do
            echo "$cc -O$o mode $m"
            "$cc" -std=gnu11 -O"$o" -fno-strict-aliasing -w -DMODE="$m" freed.c -o freed && ./freed
        done
    done
done
```

The results of modes 6 and 7 need `malloc` to return the block just freed, as
glibc does here; mode 6 prints first whether it did, in what the compiler made of
the program. A run where it does not says nothing about these modes.

## Recording another difference

Record the smallest operation that distinguishes the models, the C edition
and clause, and separate observations for each compiler with version, target
and flags. Include a reproducer and link the Click fixture that establishes
the current rule. Mark untested cases explicitly. Keep proposed changes
separate from observed behavior.
