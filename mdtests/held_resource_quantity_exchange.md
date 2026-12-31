# A held atomic field counts an ordinary memory resource

Exchange returns exactly the old units. The caller can use the count's
lower bound without an extra postcondition on `exchange`. Release supplies
one unit for the new value.

```c filename=exchange.c
#include <stdatomic.h>

int exchange(atomic_int *p, int *data, int desired) {
    return atomic_exchange(p, desired);
}

int relay(atomic_int *p, int *data, int desired) {
    return exchange(p, data, desired);
}

void unlock(atomic_int *p, int *data) {
    atomic_exchange(p, 1);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "exchange.c";

resource payload(data: int32*) {
    owns *data;
    fact *data >= 0;
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

int32 exchange(atomic_int* p, int32* data, int32 desired) {
    owns s: spin(p, data);
    requires desired == 0 or desired == 1;
    consumes desired of payload(data);
    produces result of payload(data);
    ensures result == old(s.c.value);
    ensures s.c.value == desired;
} by {
    let { c: a } = unfold(s);
    let { result: r } = step(atomic_exchange, { c: a });
    have r == old(s.c.value);
    let s = fold(spin(p, data), { c: a });
    step();
    close();
}

int32 relay(atomic_int* p, int32* data, int32 desired) {
    owns s: spin(p, data);
    requires desired == 0 or desired == 1;
    consumes desired of payload(data);
    produces result of payload(data);
    ensures result == old(s.c.value);
    ensures s.c.value == desired;
} by {
    let { result: r } = step(exchange, { s: s });
    have 0 <= r;
    step();
    close();
}

void unlock(atomic_int* p, int32* data) {
    owns s: spin(p, data);
    consumes payload(data);
    ensures s.c.value == 1;
} by {
    let { c: a } = unfold(s);
    step(atomic_exchange, { c: a });
    let s = fold(spin(p, data), { c: a });
    step();
    close();
}
```

```expect
pass
```
