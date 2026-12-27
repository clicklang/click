# a joined thread may have closed a resource with another witness

The worker stores another cell and closes `part(j, w)` with it. The word `w` is
the same after the join, but the witness is not, so `a == b` does not hold.

```c filename=witness_after_join.c
#include <pthread.h>
#include <stddef.h>

struct job { unsigned long key; int *q; unsigned long tag; unsigned long word; };

void *worker(void *arg) {
    struct job *j = arg;
    int *q = j->q;
    j->tag = 8;
    j->word = (unsigned long)q;
    return NULL;
}

int g(struct job *j) {
    pthread_t handle;
    unsigned long a;
    unsigned long b;
    a = j->word;
    if (pthread_create(&handle, NULL, worker, j) != 0) return 5;
    (void)pthread_join(handle, NULL);
    b = j->word;
    if (a == b) return 5;
    return 7;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";

resource part(j: struct job*, w: uint64) {
    owns j->tag;
    owns j->word;
    let cell: int32* where w == address(cell) + j->tag and j->word == address(cell);
}

verifying "witness_after_join.c";

void *worker(void *arg) {
    views (arg as (struct job *))->key;
    views (arg as (struct job *))->q;
    requires (arg as (struct job *))->key == address((arg as (struct job *))->q) + 8u64;
    owns part(arg as (struct job *), (arg as (struct job *))->key);
} by {
    step();
    step();
    step();
    unfold(part(j, j->key));
    step();
    step();
    step();
    have j->word == address(q);
    fold(part(j, j->key));
    step_until(function.exit);
    close();
}

int32 g(struct job* j) {
    views j->key;
    views j->q;
    requires j->key == address(j->q) + 8u64;
    owns part(j, j->key);
    ensures result == 5;
} by {
    step();
    step();
    step();
    unfold(part(j, j->key));
    step();
    fold(part(j, j->key));
    let { child: child } = step(pthread_create);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step(pthread_join, { child: child });
    unfold(part(j, j->key));
    step();
    fold(part(j, j->key));
    have a == b by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `a == b`
```
