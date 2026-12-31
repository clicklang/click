# A failed thread create takes back a fold

Whether the create failed is not known until its result is tested, so the resources held at
the create come back in that arm. A fold made before the test is not one of them: `bx(1)`
holds the pointer it held at the create again, not `y`. When the create fails, `f` returns 2.

```c filename=t.c
#include <pthread.h>
void *worker(void *a) { return 0; }
int two(int *p, int *q) { *p = 1; *q = 2; return *p; }
int f(int *y, int *z) {
    pthread_t t;
    int r = pthread_create(&t, 0, worker, z);
    if (r != 0) return two(y, y);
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
    consumes inner(y);
    owns z[0..1];
    requires y != 0;
    ensures result == 1;
} by {
    step(); step(); step(); step();
    let { q: x } = unfold(bx(1));
    unfold(inner(x));
    fold(bx(1));
    branch {
        true => {
            let { q: w } = unfold(bx(1));
            have w == y by { close(); }
            step(two);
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
fail: could not establish `w == y`
```
