# A pointer a search returned is usable while its object lives

Another local that ended, another block that was freed, and an earlier value of
the pointer do not matter.

```c filename=t.c
#include <stdlib.h>

int *find(int *a, int n);

int other_local(void) {
    int a[3];
    int *e = 0;
    {
        int b[2];
        e = find(b, 2);
    }
    e = find(a, 3);
    return e == a;
}

int other_block(void) {
    int *m = malloc(12);
    if (m == 0) return 0;
    int *z = malloc(8);
    if (z == 0) { free(m); return 0; }
    int *y = find(z, 2);
    int *e = find(m, 3);
    free(z);
    int r = e == 0;
    free(m);
    return r;
}

int *in_the_callers_array(int *p, int n) {
    int l = 1;
    return find(p, n);
}

int each_pass(int n) {
    int c = 0;
    for (int i = 0; i < n; i++) {
        int b[2];
        int *e = find(b, 2);
        c = e == b;
    }
    return c;
}
```

```click
verifying "t.c";

extern int32* find(int32* a, int32 n) {
    requires 0 < n;
    ensures exists (k: int32) { 0 <= k and k < n and result == a + k };
    ensures same_allocation(result, a);
}

int32 other_local() { ensures 0 <= result; }
int32 other_block() { ensures 0 <= result; }
int32* in_the_callers_array(int32* p, int32 n) {
    requires 0 < n;
    ensures exists (k: int32) { 0 <= k and k < n and result == p + k };
}
int32 each_pass(int32 n) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i;
        maintain by {
            step_until(loop(0).back_edge);
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
