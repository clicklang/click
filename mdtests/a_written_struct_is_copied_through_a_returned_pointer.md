# A written struct is copied through a returned pointer

Each member is written under either name, or by a call that promises it
`defined`. The padding after `tag` stays unwritten: it holds no value.

```c filename=copy.c
#include <stdlib.h>
struct s { char tag; int x; };
struct s *same(struct s *p) {
    return p;
}
int g(struct s u) {
    return u.x;
}
int local_copy(void) {
    struct s v;
    struct s u;
    struct s *q = same(&v);
    v.tag = 1;
    q->x = 4;
    u = *q;
    return u.x;
}
int malloc_copy(void) {
    struct s *p = malloc(sizeof(struct s));
    struct s u;
    if (!p) return 4;
    struct s *q = same(p);
    p->x = 4;
    q->tag = 1;
    u = *q;
    free(p);
    return u.x;
}
int argument(void) {
    struct s v;
    struct s *q = same(&v);
    q->tag = 1;
    v.x = 4;
    return g(*q);
}
void set(struct s *p) {
    p->tag = 1;
    p->x = 4;
}
int written_by_a_call(void) {
    struct s v;
    struct s u;
    struct s *q = same(&v);
    set(&v);
    u = *q;
    return u.x;
}
```

```click
verifying "copy.c";

struct s* same(struct s* p) {
    ensures result == p;
}

int32 g(struct s u) {
    ensures result == u.x;
}

int32 local_copy() {
    ensures result == 4;
}

int32 malloc_copy() {
    ensures result == 4;
}

int32 argument() {
    ensures result == 4;
}

void set(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->tag);
    ensures defined(p->x);
    ensures p->x == 4;
}

int32 written_by_a_call() {
    ensures result == 4;
}
```

```expect
pass
```
