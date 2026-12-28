# A collector can consume two rights and choose its own return value

The successful path uses both worker outputs. A proof of the collector must discharge both rights even though the C return reports only a count.

```c filename=completion_collect_two.c
#include <pthread.h>
void *write_one(void *p) {
    int *q = p;
    *q = 1;
    return p;
}
int finish(pthread_t a, pthread_t b) {
    pthread_join(b, 0);
    pthread_join(a, 0);
    return 2;
}
int run(int *p, int *q) {
    pthread_t a;
    pthread_t b;
    if (pthread_create(&a, 0, write_one, p) != 0) return 0;
    if (pthread_create(&b, 0, write_one, q) != 0) return pthread_join(a, 0);
    int count = finish(a, b);
    return *p + *q + count;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_collect_two.c";

void *write_one(void *p) {
    owns (p as (int32 *))[0..1];
    ensures (p as (int32 *))[0] == 1;
    ensures result == p;
}

int finish(pthread_t a, pthread_t b) {
    consumes first: completion(a);
    consumes second: completion(b);
    ensures result == 2;
} by {
    step(pthread_join, { child: second });
    step(pthread_join, { child: first });
    step();
    close();
}

int run(int *p, int *q) {
    owns *p;
    owns *q;
    ensures result == 0 or result == 4;
} by {
    have separate(memory(*q), memory(*p)) by close();
    step();
    step();
    let { child: one } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    let { child: two } = step(pthread_create);
    branch {
        true => { step(pthread_join, { child: one }); step(); close(); }
        false => {}
    }
    step();
    step(finish, { first: one, second: two });
    have call(finish, 0).completion(0).result == p by close();
    have call(finish, 0).completion(1).result == q by close();
    step();
    have *q == 1 by close();
    have *p == 1 by close();
    step();
    close();
}
```

```expect
pass
```
