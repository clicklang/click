# A free in one branch is kept after the join

`r` equals `p`, and one branch frees the block. After the branches `r` may be freed, so comparing it is refused.

```c filename=a_free_in_one_branch_is_kept_after_the_join.c
#include <stdlib.h>

int h(int *p, int *r, int error) {
    int c;
    if (error != 0) {
        free(p);
        c = 1;
    } else {
        c = 0;
    }
    int e = r == 0;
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

verifying "a_free_in_one_branch_is_kept_after_the_join.c";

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
            fold(maybe(p, error));
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
