# A pointer two arms assign is compared after the join

The join forgets which pointer `z` is. `branch ensuring` carries what the comparison
needs: in `f`, `z` is null or live, and in `g`, `z` is live whether it is `q` or the
new block.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *z = p;
    if (c) {
        z = 0;
    }
    int r = z == q;
    free(n);
    return r;
}
int g(int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *z = q;
    if (c) {
        z = n;
    }
    int r = z == q;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* q, int32 c) {
    views p[0..1];
    views q[0..1];
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(statement(3).entry);
    branch ensuring { fact z == 0 or viewable(z[0..1]); } {
        true => { step(); have z == 0 or viewable(z[0..1]) by { close(); } }
        false => { have viewable(z[0..1]) by { close(); } have z == 0 or viewable(z[0..1]) by { close(); } }
    }
    step_until(function.exit);
    close();
}

int32 g(int32* q, int32 c) {
    owns *q;
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(statement(3).entry);
    branch ensuring { fact viewable(z[0..1]); } {
        true => { step(); have viewable(z[0..1]) by { close(); } }
        false => { have viewable(z[0..1]) by { close(); } }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
