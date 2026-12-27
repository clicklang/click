# A new block is compared with a place a contract does not name

`scan` returns null or a pointer into `a`, at a place its contract does not
name. In the case where `e` is not null, `let k = obtain(...)` names the place,
which shows that `e` is in the live block.

```c filename=t.c
#include <stdlib.h>
int *scan(int *a, int n);
int f(void) {
    int *m = malloc(16);
    if (m == 0) return 0;
    int *e = scan(m, 4);
    int r = e == m;
    free(m);
    return r;
}
```

```click
verifying "t.c";

extern int32* scan(int32* a, int32 n) {
    requires n == 4;
    ensures result == 0 or exists (k: int32) {
        0 <= k and k < n and result == a + k
    };
}

int32 f() {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); }
        false => {}
    }
    step_until(statement(3).entry);
    if e == 0 {
        step_until(function.exit);
    } else {
        let k = obtain(exists (k: int32) {
            0 <= k and k < 4 and e == m + k
        });
        step_until(function.exit);
    }
}
```

```expect
pass
```
