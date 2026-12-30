# memmove deletes and inserts array elements

```c filename=array.c
#include <string.h>
struct pair { char tag; int value; };
void delete_at(unsigned char *a, unsigned long n, unsigned long i) {
    memmove(a + i, a + i + 1, n - i - 1);
}
struct buffer { unsigned long length; unsigned char *data; };
void delete_from_buffer(struct buffer *b, unsigned long i) {
    memmove(b->data + i, b->data + i + 1, b->length - i - 1);
}
void delete_first_pointer(int **a, unsigned long n) {
    memmove(a, a + 1, n * sizeof(int *));
}
void insert_first_int(int *a, unsigned long n) {
    memmove(a + 1, a, n * sizeof(int));
}
void delete_first_pair(struct pair *a) { memmove(a, a + 1, 2 * sizeof(struct pair)); }
void move_one(int *a) { memmove(a, a + 1, sizeof(int)); }
```

```click
import click::bytes;
import click::integer;

verifying "array.c";

void delete_at(uint8* a, uint64 n, uint64 i) {
    requires i < n;
    requires n < 1000u64;
    requires 1 < to_integer(n) - to_integer(i);
    owns a[0..n];
} by {
    apply(integer::uint64_subtract_to_integer(n, i));
    have 1 <= to_integer(n - i) by close();
    apply(integer::uint64_subtract_to_integer(n - i, 1u64));
    have to_integer(i) + to_integer(n - i - 1u64) <= 18446744073709551615 by close();
    apply(integer::uint64_add_to_integer(i, n - i - 1u64));
    have i + (n - i - 1u64) <= n by close();
    have forall (k: uint64) { 0u64 <= k and k < (n - i - 1u64 : uint64) implies defined((a + i + 1)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= (i + 1u64) + k and to_integer((i + 1u64) + k) < to_integer(n) by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined(a[k]) }, (i + 1u64) + k);
                have a + ((i + 1u64) + k) == (a + i + 1) + k by { close(); }
                close();
            }
        }
    }
    step(memmove, { before: 0u64, after: 1u64 });
    apply(bytes::copied_bytes(a + i, old(a + i + 1), n - i - 1u64));
    apply(click::separation::separate_adjacent_ranges(a, 0u64, i, n));
    apply(click::separation::separate_adjacent_ranges(a, i, i + (n - i - 1u64), n));
    apply(click::separation::contains_rebase(a, i, i + (n - i - 1u64)));
    apply(click::separation::contains_subrange(a, i, n, i, i + (n - i - 1u64)));
    have forall (k: uint64) { 0u64 <= k and k < n implies defined(a[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < n by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < n implies defined(a[k]) }), k);
                if k < i {
                    have contains(memory(a[0u64..i]), memory(a[k])) by { apply(click::separation::contains_element(a, 0u64, i, k)); }
                    have separate(statement(0).footprint, memory(a[k])) by { close(); }
                    close();
                } else {
                    if to_integer(k) < to_integer(i) + to_integer(n - i - 1u64) {
                        have 0u64 <= k - i and k - i < (n - i - 1u64 : uint64) by { close(); }
                        instantiate(forall (k: uint64) { 0u64 <= k and k < (n - i - 1u64 : uint64) implies defined((a + i)[k]) }, k - i);
                        have to_integer(k - i) == to_integer(k) - to_integer(i) by { close(); }
                        have a + k == (a + i) + (k - i) by { close(); }
                        close();
                    } else {
                        have contains(memory(a[i + (n - i - 1u64)..n]), memory(a[k])) by { apply(click::separation::contains_element(a, i + (n - i - 1u64), n, k)); }
                        have separate(statement(0).footprint, memory(a[k])) by { close(); }
                        close();
                    }
                }
            }
        }
    }
    step();
    close();
}

void delete_from_buffer(struct buffer* b, uint64 i) {
    let n = b->length;
    views *b;
    owns b->data[0..n];
    requires i < n;
    requires n < 1000u64;
    requires 1 < to_integer(n) - to_integer(i);
} by {
    apply(integer::uint64_subtract_to_integer(b->length, i));
    have 1 <= to_integer(b->length - i) by close();
    apply(integer::uint64_subtract_to_integer(b->length - i, 1u64));
    have to_integer(i) + to_integer(b->length - i - 1u64) <= 18446744073709551615 by close();
    apply(integer::uint64_add_to_integer(i, b->length - i - 1u64));
    have i + (b->length - i - 1u64) <= b->length by close();
    have forall (k: uint64) { 0u64 <= k and k < (b->length - i - 1u64 : uint64) implies defined((b->data + i + 1)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= (i + 1u64) + k and to_integer((i + 1u64) + k) < to_integer(b->length) by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < b->length implies defined(b->data[k]) }, (i + 1u64) + k);
                have b->data + ((i + 1u64) + k) == (b->data + i + 1) + k by { close(); }
                close();
            }
        }
    }
    step(memmove, { before: 0u64, after: 1u64 });
    apply(bytes::copied_bytes(b->data + i, old(b->data + i + 1), b->length - i - 1u64));
    apply(click::separation::separate_adjacent_ranges(b->data, 0u64, i, b->length));
    apply(click::separation::separate_adjacent_ranges(b->data, i, i + (b->length - i - 1u64), b->length));
    apply(click::separation::contains_rebase(b->data, i, i + (b->length - i - 1u64)));
    apply(click::separation::contains_subrange(b->data, i, b->length, i, i + (b->length - i - 1u64)));
    have forall (k: uint64) { 0u64 <= k and k < b->length implies defined(b->data[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < b->length by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < b->length implies defined(b->data[k]) }), k);
                if k < i {
                    have contains(memory(b->data[0u64..i]), memory(b->data[k])) by { apply(click::separation::contains_element(b->data, 0u64, i, k)); }
                    have separate(statement(0).footprint, memory(b->data[k])) by { close(); }
                    close();
                } else {
                    if to_integer(k) < to_integer(i) + to_integer(b->length - i - 1u64) {
                        have 0u64 <= k - i and k - i < (b->length - i - 1u64 : uint64) by { close(); }
                        instantiate(forall (k: uint64) { 0u64 <= k and k < (b->length - i - 1u64 : uint64) implies defined((b->data + i)[k]) }, k - i);
                        have to_integer(k - i) == to_integer(k) - to_integer(i) by { close(); }
                        have b->data + k == (b->data + i) + (k - i) by { close(); }
                        close();
                    } else {
                        have contains(memory(b->data[i + (b->length - i - 1u64)..b->length]), memory(b->data[k])) by { apply(click::separation::contains_element(b->data, i + (b->length - i - 1u64), b->length, k)); }
                        have separate(statement(0).footprint, memory(b->data[k])) by { close(); }
                        close();
                    }
                }
            }
        }
    }
    step();
    close();
}

void delete_first_pointer(int32** a, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns a[0..n + 1u64];
} by {
    apply(integer::uint64_multiply_to_integer(n, 8u64));
    apply(integer::uint64_add_to_integer(n * 8u64, 8u64));
    step(memmove, { before: 0u64, after: 8u64 });
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((a)[k]) } by {
        intro() {
            intro() {
                have to_integer(k * 8u64) == 8 * to_integer(k) by { close(); }
                have to_integer(n * 8u64) == 8 * to_integer(n) by { close(); }
                have 0u64 <= (1u64 + k) and to_integer((1u64 + k)) < to_integer(n + 1u64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) }), (1u64 + k));
                apply(integer::pointer_add_add(a, 1u64, k));
                apply(integer::pointer_add_bytes(a, k));
                apply(integer::pointer_add_bytes(a + 1, k));
                apply(bytes::decode_pointer(old((a + 1) + k)));
                have at(function.entry, defined(((a + 1) + k)[0])) by { close(); }
                apply(bytes::representation_part(((a) as Pointer) as (uint8*), old(((a + 1) as Pointer) as (uint8*)), n * 8u64, k * 8u64, 8u64));
                apply(bytes::decode_pointer((a) + k));
                have defined(((a) + k)[0]) by { close(); }
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and to_integer(k) < to_integer(n + 1u64) by { close(); }
                if k < n {
                    instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined(a[k]) }, k);
                    close();
                } else {
                    have to_integer(n + 1u64) == to_integer(n) + 1 by { close(); }
                    have to_integer(k) == to_integer(n) by { close(); }
                    have k == n by { close(); }
                    instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) }), n);
                    apply(click::separation::separate_adjacent_ranges((a as Pointer) as (uint8*), 0u64, n * 8u64, n * 8u64 + 8u64));
                    have separate(statement(0).footprint, memory(((a as Pointer) as (uint8*))[n * 8u64..n * 8u64 + 8u64])) by { close(); }
                    apply(integer::pointer_add_bytes(a, n));
                    have separate(statement(0).footprint, memory((((a + n) as Pointer) as (uint8*))[0u64..8u64])) by { close(); }
                    have representation(((a + n) as Pointer) as (uint8*), 0u64, 8u64) == old(representation(((a + n) as Pointer) as (uint8*), 0u64, 8u64)) by { close(); }
                    apply(bytes::decode_pointer(old(a + n)));
                    have at(function.entry, defined((a + n)[0])) by { close(); }
                    apply(bytes::decode_pointer(a + n));
                    have defined((a + n)[0]) by { close(); }
                    have defined(a[n]) by { close(); }
                    close();
                }
            }
        }
    }
    step();
    close();
}

void insert_first_int(int32* a, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns a[0..n + 1u64];
} by {
    apply(integer::uint64_multiply_to_integer(n, 4u64));
    have to_integer(n * 4u64) <= 9223372036854775807 by close();
    step(memmove, { before: 4u64, after: 0u64 });
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((a + 1)[k]) } by {
        intro() {
            intro() {
                have to_integer(k * 4u64) == 4 * to_integer(k) by { close(); }
                have to_integer(n * 4u64) == 4 * to_integer(n) by { close(); }
                have 0u64 <= k and to_integer(k) < to_integer(n + 1u64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) }), k);
                apply(integer::pointer_add_add(a, 1u64, k));
                apply(integer::pointer_add_bytes(a, k));
                apply(integer::pointer_add_bytes(a + 1, k));
                apply(bytes::decode_signed(old((a) + k)));
                have at(function.entry, defined(((a) + k)[0])) by { close(); }
                apply(bytes::representation_part(((a + 1) as Pointer) as (uint8*), old(((a) as Pointer) as (uint8*)), n * 4u64, k * 4u64, 4u64));
                apply(bytes::decode_signed((a + 1) + k));
                have defined(((a + 1) + k)[0]) by { close(); }
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and to_integer(k) < to_integer(n + 1u64) by { close(); }
                if 0u64 < k {
                    have 0u64 <= k - 1u64 and k - 1u64 < n by { close(); }
                    have to_integer(k - 1u64) == to_integer(k) - 1 by { close(); }
                    instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined((a + 1)[k]) }, k - 1u64);
                    apply(integer::pointer_add_add(a, 1u64, k - 1u64));
                    have (1u64 + (k - 1u64) : uint64) == k by { close(); }
                    close();
                } else {
                    have k == 0u64 by { close(); }
                    instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < (n + 1u64 : uint64) implies defined(a[k]) }), 0u64);
                    apply(click::separation::separate_adjacent_ranges((a as Pointer) as (uint8*), 0u64, 4u64, 4u64 + n * 4u64));
                    apply(click::separation::contains_rebase((a as Pointer) as (uint8*), 4u64, 4u64 + n * 4u64));
                    have separate(statement(0).footprint, memory(((a as Pointer) as (uint8*))[0u64..4u64])) by { close(); }
                    apply(integer::pointer_add_bytes(a, 0u64));
                    have separate(statement(0).footprint, memory((((a + 0u64) as Pointer) as (uint8*))[0u64..4u64])) by { close(); }
                    have representation(((a + 0u64) as Pointer) as (uint8*), 0u64, 4u64) == old(representation(((a + 0u64) as Pointer) as (uint8*), 0u64, 4u64)) by { close(); }
                    apply(bytes::decode_signed(old(a + 0u64)));
                    have at(function.entry, defined((a + 0u64)[0])) by { close(); }
                    apply(bytes::decode_signed(a + 0u64));
                    have defined((a + 0u64)[0]) by { close(); }
                    have defined(a[0u64]) by { close(); }
                    close();
                }
            }
        }
    }
    step();
    close();
}

void delete_first_pair(struct pair* a) {
    owns a[0..3];
} by {
    apply(bytes::decode_signed(&(a + 1)->tag));
    have defined((a + 1)->tag) by { close(); }
    apply(bytes::decode_signed(&(a + 1)->value));
    have defined((a + 1)->value) by { close(); }
    apply(bytes::decode_signed(&(a + 2)->tag));
    have defined((a + 2)->tag) by { close(); }
    apply(bytes::decode_signed(&(a + 2)->value));
    have defined((a + 2)->value) by { close(); }
    step(memmove, { before: 0u64, after: 8u64 });
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 16u64, 0u64, 1u64));
    apply(bytes::decode_signed(&(a + 0)->tag));
    have defined((a + 0)->tag) by { close(); }
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 16u64, 4u64, 4u64));
    apply(bytes::decode_signed(&(a + 0)->value));
    have defined((a + 0)->value) by { close(); }
    have at(function.entry, defined((a + 2)->tag)) by { close(); }
    apply(bytes::decode_signed(old(&(a + 2)->tag)));
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 16u64, 8u64, 1u64));
    apply(bytes::decode_signed(&(a + 1)->tag));
    have bytes::written<int8>(representation(old(((&(a + 2)->tag) as Pointer) as (uint8*)), 0u64, 1u64)) by { close(); }
    have bytes::written<int8>(representation(((&(a + 1)->tag) as Pointer) as (uint8*), 0u64, 1u64)) by { close(); }
    have defined((a + 1)->tag) by { close(); }
    have at(function.entry, defined((a + 2)->value)) by { close(); }
    apply(bytes::decode_signed(old(&(a + 2)->value)));
    have bytes::written<int32>(representation(old(((&(a + 2)->value) as Pointer) as (uint8*)), 0u64, 4u64)) by { close(); }
    apply(bytes::representation_part(a as (uint8*), old((a + 1) as (uint8*)), 16u64, 12u64, 4u64));
    apply(bytes::decode_signed(&(a + 1)->value));
    have bytes::written<int32>(representation(((&(a + 1)->value) as Pointer) as (uint8*), 0u64, 4u64)) by { close(); }
    have defined((a + 1)->value) by { close(); }
    step();
    close();
}

void move_one(int32* a) {
    owns a[0..2];
    ensures a[0] == old(a[1]);
} by {
    apply(bytes::decode_signed(a + 1));
    have defined((a + 1)[0]) by { close(); }
    step(memmove, { before: 0u64, after: 4u64 });
    apply(bytes::decode_signed(a));
    have defined(a[0]) by { close(); }
    step();
    close();
}
```

```expect
pass
```
