# a lock may acquire a resource closed with another witness

Another thread can run `set` between the unlock and the second lock, so the
witness of `words(p, w)` is not the one before, and `a == b` does not hold.

```c filename=witness_after_lock.c
#include <pthread.h>
#include <stddef.h>

struct box { pthread_mutex_t mu; unsigned long tag; unsigned long word; };

void set(struct box *p, int *q, unsigned long w) {
    pthread_mutex_lock(&p->mu);
    p->tag = 8;
    p->word = (unsigned long)q;
    pthread_mutex_unlock(&p->mu);
}

int g(struct box *p, unsigned long w) {
    unsigned long a;
    unsigned long b;
    pthread_mutex_lock(&p->mu);
    a = p->word;
    pthread_mutex_unlock(&p->mu);
    pthread_mutex_lock(&p->mu);
    b = p->word;
    pthread_mutex_unlock(&p->mu);
    if (a == b) return 5;
    return 7;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";

resource words(p: struct box*, w: uint64) {
    owns p->tag;
    owns p->word;
    let cell: int32* where w == address(cell) + p->tag and p->word == address(cell);
}

resource state(p: struct box*, w: uint64) {
    field n: int32;
    owns words(p, w);
}

verifying "witness_after_lock.c";

void set(struct box* p, int32* q, uint64 w) {
    requires w == address(q) + 8u64;
    owns access: mutex_use(&p->mu, state(p, w));
} by {
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    unfold(words(p, w));
    step();
    step();
    have p->word == address(q);
    fold(words(p, w));
    let next = fold(state(p, w), { n: 0 });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step_until(function.exit);
    close();
}

int32 g(struct box* p, uint64 w) {
    owns access: mutex_use(&p->mu, state(p, w));
    ensures result == 5;
} by {
    step();
    step();
    let { guard: g1, state: s1 } = step(pthread_mutex_lock, { access: access });
    unfold(s1);
    unfold(words(p, w));
    step();
    fold(words(p, w));
    let n1 = fold(state(p, w), { n: 0 });
    step(pthread_mutex_unlock, { access: access, guard: g1, state: n1 });
    let { guard: g2, state: s2 } = step(pthread_mutex_lock, { access: access });
    unfold(s2);
    unfold(words(p, w));
    step();
    have a == b by close();
    fold(words(p, w));
    let n2 = fold(state(p, w), { n: 0 });
    step(pthread_mutex_unlock, { access: access, guard: g2, state: n2 });
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `a == b`
```
