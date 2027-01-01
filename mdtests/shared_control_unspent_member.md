# An acquired control only authorizes the spend checked in the body

A worker can return a payload unchanged. It cannot charge a member to the
population merely by declaring a consumption and acquiring its authority.

```c filename=check.c
#include <stdatomic.h>
void lock(atomic_int *p, unsigned int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {
    }
}

void unlock(atomic_int *p, unsigned int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void visit(atomic_int *p, unsigned *data) {
    lock(p, data);
    unlock(p, data);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "check.c";

authorized resource credit(p: uint32*) {}

resource payload(p: uint32*) {
    owns *p;
    owns authority(credit(p));
}

resource gate(p: void*, data: uint32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    fact 0 <= c.value;
    fact c.value <= 1;
    owns (c.value) of payload(data);
}

void lock(atomic_int* p, uint32* data) diverges {
    shares gate(p, data) as s;
    produces payload(data);
} by {
    step();
    loop diverges {
        shares gate(p, data) as s;
        initialize by close();
        maintain by {
            with(s) {
                step(atomic_exchange, { c: s.c });
            }
        }
    }
    step();
    close();
}

void unlock(atomic_int* p, uint32* data) {
    shares gate(p, data) as s;
    consumes payload(data);
} by {
    step();
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
    step();
    close();
}

void visit(atomic_int* p, uint32* data) diverges {
    shares gate(p, data) as s;
    consumes credit(data);
} by {
    step(lock, { s: s });
    step(unlock, { s: s });
    step();
    close();
}
```

```expect
fail: to be spent under the acquired authority
```
