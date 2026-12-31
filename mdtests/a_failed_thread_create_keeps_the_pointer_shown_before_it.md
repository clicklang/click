# A failed thread create keeps the pointer shown before it

The resource that comes back when the create fails is the one held at the create, so it
still holds the pointer an opening before the create showed.

```c filename=t.c
#include <pthread.h>
void *worker(void *a) { return 0; }
int two(int *p, int *q) { *p = 1; *q = 2; return *p; }
int f(int *y, int *z) {
    pthread_t t;
    int r = pthread_create(&t, 0, worker, z);
    if (r != 0) return 1;
    pthread_join(t, 0);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource inner(q: int32*) { owns q[0..1]; }
resource bx(n: int32) { let q: int32* where q != 0; owns inner(q); }
void* worker(void* a) {
    owns ((a as (int32*)))[0..1];
} by { step(); close(); }
int32 two(int32* p, int32* q) {
    owns inner(p);
    owns inner(q);
    ensures result == 1;
} by {
    unfold(inner(p)); unfold(inner(q));
    step(); step(); step();
    fold(inner(p)); fold(inner(q));
    close();
}
int32 f(int32* y, int32* z) {
    owns bx(1);
    owns inner(y);
    owns z[0..1];
    requires y != 0;
    ensures result == 1;
} by {
    let { q: x } = unfold(bx(1));
    fold(bx(1));
    step(); step(); step(); step();
    branch {
        true => {
            let { q: w } = unfold(bx(1));
            have w == x by { close(); }
            fold(bx(1));
            step_until(function.exit);
            close();
        }
        false => { }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
