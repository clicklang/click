# A struct copy reads the members a call promised `defined`

The callee owns the struct as `uninitialized` and promises each member
`defined`. The copy carries the promised values, over any the destination held.

```c filename=copy.c
#include <stdlib.h>
#include <string.h>
struct s { char tag; int x; };
void set(struct s *p) {
    p->tag = 1;
    p->x = 4;
}
struct a { int e[2]; int *q; };
void fill(struct a *p, int *q) {
    p->e[0] = 4;
    p->e[1] = 5;
    p->q = q;
}
struct b { unsigned char c; unsigned char d; };
int local_copy(void) {
    struct s v;
    struct s u;
    u.tag = 7;
    u.x = 7;
    set(&v);
    u = v;
    v.x = 9;
    return u.x;
}
int malloc_copy(void) {
    struct s *p = malloc(sizeof(struct s));
    struct s u;
    if (!p) return 4;
    set(p);
    u = *p;
    free(p);
    return u.x;
}
int array_and_pointer_members(void) {
    int n = 3;
    struct a v;
    struct a u;
    fill(&v, &n);
    u = v;
    return u.e[0];
}
int memset_copy(void) {
    struct b v;
    struct b u;
    memset(&v, 0, sizeof(struct b));
    u = v;
    return 4;
}
```

```click
verifying "copy.c";

void set(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->tag);
    ensures defined(p->x);
    ensures p->x == 4;
}

void fill(struct a* p, int32* q) {
    owns uninitialized(p[0..1]);
    ensures defined(p->e[0]);
    ensures defined(p->e[1]);
    ensures defined(p->q);
    ensures p->e[0] == 4;
}

int32 local_copy() {
    ensures result == 4;
}

int32 malloc_copy() {
    ensures result == 4;
}

int32 array_and_pointer_members() {
    ensures result == 4;
}

int32 memset_copy() {
    ensures result == 4 by {
        step_until(statement(3).entry);
        instantiate((0u64..2u64).all(|j| {
            defined((&v as (uint8*))[j]) and (&v as (uint8*))[j] == 0u8
        }), 0u64);
        instantiate((0u64..2u64).all(|j| {
            defined((&v as (uint8*))[j]) and (&v as (uint8*))[j] == 0u8
        }), 1u64);
        have defined(v.c) by close();
        have defined(v.d) by close();
        step();
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
