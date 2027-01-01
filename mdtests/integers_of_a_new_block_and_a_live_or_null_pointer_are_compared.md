# Integers of a new block and a pointer that is live or null are compared

A view shows that the object is live. So does a folded resource whose body owns it,
or owns it unless the pointer is null, and one that passes the pointer to such a
resource. Two integers of older pointers are not checked.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int viewed(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int null(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int folded(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int nested(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int older(int *p, int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)p == (uintptr_t)q;
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource maybe(q: int32*) { if q != 0 { owns q[0..1]; } }
resource outer(q: int32*) { owns maybe(q); }

int32 viewed(int32* q) {
    views (q as (uint8*))[0..1];
    ensures result == 0 or result == 1;
}

int32 null(int32* q) {
    requires q == 0;
    ensures result == 0 or result == 1;
}

int32 folded(int32* q) {
    owns maybe(q);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    if q == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(maybe(q));
        have viewable(q[0..1]) by { observe(q[0..1]); }
        have contains(memory(q[0..1]), memory((q as (uint8*))[0..1])) by { close(); }
        have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(q[0..1]), memory((q as (uint8*))[0..1]))); close(); }
        step_until(function.exit);
        fold(maybe(q));
        close();
    }
}

int32 nested(int32* q) {
    owns outer(q);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    unfold(outer(q));
    if q == 0 {
        step_until(function.exit);
        fold(outer(q));
        close();
    } else {
        unfold(maybe(q));
        have viewable(q[0..1]) by { observe(q[0..1]); }
        have contains(memory(q[0..1]), memory((q as (uint8*))[0..1])) by { close(); }
        have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(q[0..1]), memory((q as (uint8*))[0..1]))); close(); }
        step_until(function.exit);
        fold(maybe(q));
        fold(outer(q));
        close();
    }
}

int32 older(int32* p, int32* q) {
    views (p as (uint8*))[0..1];
    views (q as (uint8*))[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
