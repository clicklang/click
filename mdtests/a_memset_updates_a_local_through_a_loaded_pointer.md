# A memset updates a local through a loaded pointer

`memset` clears `x` through `d->p`, which no recorded fact says is `&x`. `x` is
0 at the return.

```c filename=a_memset_updates_a_local_through_a_loaded_pointer.c
#include <string.h>
struct box { int* p; int v; };
struct box* make(int* p);
void put(int* a, int v);
int f(void) { int x = 2; struct box* d = make(&x); put(d->p, 7); memset(d->p, 0, 4); return x; }
```

```click
verifying "a_memset_updates_a_local_through_a_loaded_pointer.c";
extern struct box* make(int* p) {
    produces *result;
    ensures aligned(result, 8);
    ensures result->p == p;
}
extern void put(int* a, int v) { owns *a; ensures *a == v; }
int f() { ensures result == 7; }
```

```expect
fail: `ensures result == 7` failed
```
