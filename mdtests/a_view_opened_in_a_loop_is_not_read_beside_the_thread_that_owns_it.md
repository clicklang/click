# A thread writes memory a loop viewed before it started

The loop opens the view of `cell(z)` and leaves by a `break`. The thread then
owns `cell(z)`, so reading `z[0]` before the join would race with its write.

```c filename=t.c
#include <pthread.h>
void *worker(void *a) { int *q = a; *q = 7; return 0; }
int f(int *z) {
    pthread_t t;
    int k;
    int x;
    int r;
    x = 0;
    k = 0;
    while (k < 1) {
        x = z[0];
        break;
    }
    r = pthread_create(&t, 0, worker, z);
    if (r != 0) return 0;
    r = z[0] - x;
    pthread_join(t, 0);
    return r;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource cell(p: int32*) { owns p[0..1]; }
void* worker(void* a) {
    owns cell(a as (int32*));
} by { unfold(cell(a as (int32*))); step(); step(); step(); fold(cell(a as (int32*))); step_until(function.exit); close(); }
int32 f(int32* z) {
    owns cell(z);
    ensures result == 0;
} by {
    step(); step(); step(); step(); step(); step();
    loop {
      decreases 1 - k;
      invariant 0 <= k and k <= 1;
      views cell(z);
      initialize by close();
      maintain by { unfold(cell(z)); step(); step(); close(); }
    }
    step(); step();
    branch { true => { step_until(function.exit); close(); } false => { } }
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `views z[0]`
```
