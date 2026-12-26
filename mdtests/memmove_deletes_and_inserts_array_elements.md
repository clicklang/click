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
    step(memmove, { before: 0u64, after: 1u64 });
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
    step(memmove, { before: 0u64, after: 1u64 });
}

void delete_first_pointer(int32** a, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns a[0..n + 1u64];
} by {
    apply(integer::uint64_multiply_to_integer(n, 8u64));
    apply(integer::uint64_add_to_integer(n * 8u64, 8u64));
    step(memmove, { before: 0u64, after: 8u64 });
}

void insert_first_int(int32* a, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns a[0..n + 1u64];
} by {
    apply(integer::uint64_multiply_to_integer(n, 4u64));
    have to_integer(n * 4u64) <= 9223372036854775807 by close();
    step(memmove, { before: 4u64, after: 0u64 });
}

void delete_first_pair(struct pair* a) {
    owns a[0..3];
} by {
    step(memmove, { before: 0u64, after: 8u64 });
}

void move_one(int32* a) {
    owns a[0..2];
    ensures a[0] == old(a[1]);
} by {
    apply(bytes::decode_signed(a + 1));
    step(memmove, { before: 0u64, after: 4u64 });
    apply(bytes::decode_signed(a));
    step();
    close();
}
```

```expect
pass
```
