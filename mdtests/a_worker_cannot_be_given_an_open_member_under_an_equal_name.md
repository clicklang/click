# A worker cannot be given a member whose body is open

`j == k`, so the worker would write the cell `f` holds exposed, and `f` would
be proved to return 7 although the worker stores 9.

```c filename=a_worker_cannot_be_given_an_open_member_under_an_equal_name.c
#include <pthread.h>
#include <stddef.h>
struct job { int pool; int cell[1]; };
void *worker(void *argument) {
    struct job *j = argument;
    j->cell[0] = 9;
    return NULL;
}
int f(struct job *j, struct job *k) {
    pthread_t t;
    j->cell[0] = 7;
    if (pthread_create(&t, NULL, worker, k) != 0) return 7;
    pthread_join(t, NULL);
    return j->cell[0];
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
authorized resource slot(j: struct job*) { owns j->cell[0..1]; }
verifying "a_worker_cannot_be_given_an_open_member_under_an_equal_name.c";
void* worker(void* argument) {
    owns slot(argument as (struct job *));
    ensures result == 0;
} by {
    step();
    step();
    unfold(slot(j));
    step();
    fold(slot(j));
    step();
    close();
}
int32 f(struct job* j, struct job* k) {
    requires j == k;
    owns slot(j);
    ensures result == 7;
} by {
    step();
    unfold(slot(j));
    step();
    step();
    branch { true => {  fold(slot(j)); step(); close(); } false => {} }
    step();
    have j->cell[0] == 7;
    step();
    fold(slot(j));
    close();
}
```

```expect
fail: population body is open
```
