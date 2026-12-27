# One optional pointer can transfer or lend a buffer

A null slot holds no payload. Both insertion functions store the same pointer
bits in an empty slot. The owning contract moves the buffer into the slot,
and taking it moves the buffer back out. Destruction frees it. The borrowed
contracts view the same buffer. Clearing a borrowed slot leaves the caller
free to release its allocation, as `use_borrowed` does after reading it.

The slot cell is separate from the payload. The proof for `use_borrowed`
separates the payload from both the slot and its local return value before
lending it. The last destructor instance uses eight-byte elements instead
of four-byte elements.

```c filename=slot.c
#include <stdlib.h>

void insert_owned(int **s, int *p) { *s = p; }
int *take_owned(int **s) {
    int *p = *s;
    *s = 0;
    return p;
}
void destroy_owned(int **s) {
    int *p = *s;
    *s = 0;
    free(p);
}

void insert_borrowed(int **s, int *p) { *s = p; }
int *take_borrowed(int **s) {
    int *p = *s;
    *s = 0;
    return p;
}
void destroy_borrowed(int **s) { *s = 0; }

int read_borrowed(int **s) { return **s; }
int *round_trip(int **s, int *p) {
    insert_owned(s, p);
    return take_owned(s);
}

int *borrow_round_trip(int **s, int *p) {
    insert_borrowed(s, p);
    return take_borrowed(s);
}

void destroy_wide(unsigned long **s) {
    unsigned long *p = *s;
    *s = 0;
    free(p);
}

int use_borrowed(int **s, int *p) {
    int value;
    insert_borrowed(s, p);
    value = read_borrowed(s);
    destroy_borrowed(s);
    free(p);
    return value;
}
```

```click
import click::separation;
verifying "slot.c";

resource buffer<T: TrivialDrop>(p: T*) {
    if p != 0 {
        owns allocation(p, sizeof(T));
        owns *p;
    }
}

void insert_owned(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    consumes buffer<int32>(p);
    produces buffer<int32>(*s);
    ensures *s == p;
}

int32* take_owned(int32** s) {
    owns *s;
    consumes buffer<int32>(*s);
    produces buffer<int32>(result);
    ensures result == old(*s);
    ensures *s == 0;
}

void destroy_owned(int32** s) {
    owns *s;
    consumes buffer<int32>(*s);
    ensures *s == 0;
} by {
    if *s != 0 {
        unfold(buffer<int32>(*s));
        step_until(function.exit);
        close();
    } else {
        unfold(buffer<int32>(*s));
        step_until(function.exit);
        close();
    }
}

void insert_borrowed(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    views buffer<int32>(p);
    ensures *s == p;
}

int32* take_borrowed(int32** s) {
    owns *s;
    views buffer<int32>(*s);
    ensures result == old(*s);
    ensures *s == 0;
}

void destroy_borrowed(int32** s) {
    owns *s;
    views buffer<int32>(*s);
    ensures *s == 0;
}

int32 read_borrowed(int32** s) {
    views *s;
    requires *s != 0;
    views buffer<int32>(*s);
    ensures result == **s;
} by {
    with(buffer<int32>(*s)) {
        step_until(function.exit);
        close();
    }
}

int32* round_trip(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    consumes buffer<int32>(p);
    produces buffer<int32>(result);
    ensures *s == 0;
    ensures result == p;
}

int32* borrow_round_trip(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    views buffer<int32>(p);
    ensures *s == 0;
    ensures result == p;
}

void destroy_wide(uint64** s) {
    owns *s;
    consumes buffer<uint64>(*s);
    ensures *s == 0;
} by {
    if *s != 0 {
        unfold(buffer<uint64>(*s));
        step_until(function.exit);
        close();
    } else {
        unfold(buffer<uint64>(*s));
        step_until(function.exit);
        close();
    }
}

int32 use_borrowed(int32** s, int32* p) {
    owns *s;
    requires *s == 0;
    requires p != 0;
    consumes buffer<int32>(p);
    ensures *s == 0;
    ensures result == old(*p);
} by {
    step();
    have separate(memory(*s), memory(*p)) by { close(); }
    have separate(memory((&value as (uint8*))[0..4]), memory(*p)) by { close(); }
    apply(separation::separate_star(memory(*s), memory((&value as (uint8*))[0..4]), memory(*p)));
    apply(separation::separate_symm(memory(*s) * memory((&value as (uint8*))[0..4]), memory(*p)));
    step() by { close(); }
    step() by { close(); }
    step();
    unfold(buffer<int32>(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
