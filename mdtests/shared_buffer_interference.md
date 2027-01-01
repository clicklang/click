# A reacquired buffer can have new contents

Another participant can change the first element while the buffer is
available. A successful exchange and a positive length justify reading
it again, with no guarantee about its previous value.

```c filename=buffer.c
#include <stdatomic.h>

int probe(atomic_int *p, int *n, int *data) {
    atomic_exchange(p, 1);
    if (!atomic_exchange(p, 0)) return 42;
    int value = 42;
    if (*n > 0) value = data[0];
    atomic_exchange(p, 1);
    return value;
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "buffer.c";

resource buffer(n: int32*, data: int32*) {
    owns *n;
    fact 0 <= *n;
    owns data[0..*n];
}

resource spin(p: void*, n: int32*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of buffer(n, data);
}

int32 probe(atomic_int* p, int32* n, int32* data) {
    shares spin(p, n, data) as guard;
    consumes *n;
    consumes *data;
    requires *n == 1;
    requires *data == 42;
    ensures result == 42;
} by {
    have *n == 1;
    have *data == 42;
    fold(buffer(n, data));
    with(guard) { step(atomic_exchange, { c: guard.c }); }
    with(guard) {
        let { result: r } = step(atomic_exchange, { c: guard.c });
        have r == 0 or r == 1;
    }
    branch {
        true => { step(); close(); }
        false => {}
    }
    unfold(buffer(n, data));
    have 0 <= *n;
    step();
    step();
    branch {
        true => {
            have 0 < *n;
            have *data == 42;
            step();
        }
        false => {}
    }
    fold(buffer(n, data));
    with(guard) { step(atomic_exchange, { c: guard.c }); }
    step();
    close();
}
```

```expect
fail: could not establish `*data == 42`
```
