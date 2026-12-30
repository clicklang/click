# A call can borrow part of a struct at a variable index

`a[i].x` is 16 bytes inside one struct of `owns a[0..2]`. Taking them out
leaves the structs before and after `a[i]`, and the bytes of `a[i]` around the
member. After each call the pieces join back into `a[0..2]`, whether the index
is an `int` or an `unsigned long` and whether the callee counts elements or
bytes.

```c filename=member.c
#include <string.h>

struct p {
    int y;
    int x[4];
};

void first_field(int *d);
void some_cells(int *d);
void one_and_the_next(int *d);
void bytes_of_the_rest(int *d);
void whole(struct p *d);

void call_each(struct p *a, int i) {
    bytes_of_the_rest(a[i].x + 1);
    first_field(&a[i].y);
    some_cells(a[i].x);
    one_and_the_next(a[i].x);
    whole(a + i);
    first_field(&a[i].y);
}

void shift_down(struct p *a, int i) {
    memmove(a[i].x, a[i].x + 1, 12);
}

void shift_up(struct p *a, int i) {
    memmove(a[i].x + 1, a[i].x, 12);
}

void call_each_wide(struct p *a, unsigned long i) {
    bytes_of_the_rest(a[i].x + 1);
    first_field(&a[i].y);
    some_cells(a[i].x);
    one_and_the_next(a[i].x);
    whole(a + i);
    first_field(&a[i].y);
}

void shift_down_wide(struct p *a, unsigned long i) {
    memmove(a[i].x, a[i].x + 1, 12);
}

void shift_up_wide(struct p *a, unsigned long i) {
    memmove(a[i].x + 1, a[i].x, 12);
}
```

```click
import click::bytes;

verifying "member.c";

extern void first_field(int32* d) {
  owns d[0..1];
  ensures true;
}

extern void some_cells(int32* d) {
  owns d[1u64..3u64];
  ensures true;
}

extern void one_and_the_next(int32* d) {
  owns d[0..1];
  views d[1..2];
  ensures true;
}

extern void bytes_of_the_rest(int32* d) {
  views (d as (uint8 *))[0u64..12u64];
  ensures true;
}

extern void whole(struct p* d) {
  owns d[0..1];
  ensures true;
}

void call_each(struct p* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..2];
  ensures true;
} by {
  step();
  step();
  step();
  step();
  step();
  step();
}

void shift_down(struct p* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..2];
  ensures true;
} by {
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[3]));
  have defined((a + i)->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[0]));
  have defined((a + i)->x[0]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  step();
  close();
}

void shift_up(struct p* a, int32 i) {
  requires 0 <= i;
  requires i < 2;
  owns a[0..2];
  ensures true;
} by {
  apply(bytes::decode_signed(&(a + i)->x[0]));
  have defined((a + i)->x[0]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  step(memmove, { before: 4u64, after: 0u64 });
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[3]));
  have defined((a + i)->x[3]) by { close(); }
  step();
  close();
}

void call_each_wide(struct p* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..2u64];
  ensures true;
} by {
  step();
  step();
  step();
  step();
  step();
  step();
}

void shift_down_wide(struct p* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..2u64];
  ensures true;
} by {
  have to_integer(i as int64) == to_integer(i) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[3]));
  have defined((a + i)->x[3]) by { close(); }
  step(memmove, { before: 0u64, after: 4u64 });
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[0]));
  have defined((a + i)->x[0]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[0]) as Pointer) as (uint8*), old(((&(a + i)->x[1]) as Pointer) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  step();
  close();
}

void shift_up_wide(struct p* a, uint64 i) {
  requires i < 2u64;
  owns a[0u64..2u64];
  ensures true;
} by {
  have to_integer(i as int64) == to_integer(i) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[0]));
  have defined((a + i)->x[0]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  step(memmove, { before: 4u64, after: 0u64 });
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 0u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[1]));
  have defined((a + i)->x[1]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 4u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[2]));
  have defined((a + i)->x[2]) by { close(); }
  apply(bytes::representation_part(((&(a + i)->x[1]) as Pointer) as (uint8*), old(((&(a + i)->x[0]) as Pointer) as (uint8*)), 12u64, 8u64, 4u64));
  apply(bytes::decode_signed(&(a + i)->x[3]));
  have defined((a + i)->x[3]) by { close(); }
  step();
  close();
}
```

```expect
pass
```
