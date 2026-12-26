# A free in one branch leaves the other branch alone

`r` equals `p`. The first branch frees the block; the second does not and may still compare `r`.

```c filename=a_free_in_one_branch_leaves_the_other_branch_alone.c
#include <stdlib.h>

int h(int *p, int *r, int error) {
    int c;
    if (error != 0) {
        free(p);
        c = 1;
    } else {
        int e = r == 0;
        c = 0;
    }
    return c;
}
```

```click
resource maybe(p: int32*, error: int32) {
    if error == 0 {
        owns allocation(p, 4);
        owns p[0..1];
    }
}

verifying "a_free_in_one_branch_leaves_the_other_branch_alone.c";

int32 h(int32* p, int32* r, int32 error) {
    requires r == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    produces maybe(p, error);
} by {
    step();
    branch ensuring {
        owns maybe(p, error);
    } {
        true => {
            step();
            step();
            fold(maybe(p, error));
        }
        false => {
            step();
            step();
            step();
            fold(maybe(p, error));
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
