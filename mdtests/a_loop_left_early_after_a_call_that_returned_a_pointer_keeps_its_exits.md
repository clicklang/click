# A loop left early after a call that returned a pointer keeps its exits

One way out of the loop has called `same` with the new block, so its result may
be to that block. The other way has not. The exits still join, and `t`, which
the loop never assigns, is compared after it.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int *same(int *p);
int f(int *r, int c) {
    int *m = make();
    int *t = r;
    int i = 0;
    while (i < 1) {
        if (c) {
            int *z = same(m);
            break;
        }
        i = i + 1;
    }
    int answer = t == r;
    free(m);
    return answer;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern int32* same(int32* p) {
    ensures 0 == 0;
}

int32 f(int32* r, int32 c) {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
