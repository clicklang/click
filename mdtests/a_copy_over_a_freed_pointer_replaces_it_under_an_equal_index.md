# A copy over a freed pointer replaces it under an equal index

The freed pointer was stored in `a[1]`, and the copy writes `a[k]` with `k == 1`:
the cell no longer holds it when it is read.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int replaced(int **a, int *q, int k) {
    int *m = malloc(4);
    a[1] = m;
    if (m == 0) return 0;
    free(m);
    memcpy(&a[k], &q, 8);
    return a[1] == 0;
}
```

```click
import click::bytes;

verifying "t.c";
int32 replaced(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires k == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[k]));
    have defined(a[k]) by { close(); }
    have &a[1] == &a[k] by { close(); }
    have representation(((&a[1]) as Pointer) as (uint8*), 0u64, 8u64) == representation(((&a[k]) as Pointer) as (uint8*), 0u64, 8u64) by { close(); }
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
