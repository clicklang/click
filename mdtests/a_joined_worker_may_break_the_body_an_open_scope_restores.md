# A joined worker may break the body an open scope restores

The worker owns the exposed `cell[0]` between the create and the join, and writes
9. The scope around both cannot close, since `slot(j)` promises 5.

```c filename=a_joined_worker_may_break_the_body_an_open_scope_restores.c
#include <pthread.h>
#include <stddef.h>
struct job { int pool; int cell[1]; };
void *worker(void *argument) { struct job *j = argument; j->cell[0] = 9; return NULL; }
int f(struct job *j) {
    pthread_t t;
    if (pthread_create(&t, NULL, worker, j) != 0) return 5;
    pthread_join(t, NULL);
    return j->cell[0];
}
```
```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
resource slot(j: struct job*) { owns j->cell[0..1]; fact j->cell[0] == 5; }
verifying "a_joined_worker_may_break_the_body_an_open_scope_restores.c";
void* worker(void* argument) {
    owns (argument as (struct job *))->cell[0..1];
    ensures result == 0;
} by { step(); step(); step(); step(); close(); }
int32 f(struct job* j) {
    owns slot(j);
    ensures result == 5;
} by {
    step();
    with(slot(j)) {
        step();
        branch { true => { step(); } false => {} }
        step();
    }
    with(slot(j)) { have j->cell[0] == 5; step(); }
    close();
}
```

```expect
fail: `fold(slot(j))` requires an exact body fact
```
