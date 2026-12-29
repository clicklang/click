# A write at a known index leaves a new block separate

`k == 0` makes `4 * k` the byte offset 0 of `a`. That says nothing of offset 0
in the block `mk` returns, which stays separate from `a[0..2]`. The same holds
at `k == 1`, where the returned cell ends at byte offset 4.

```c filename=a_write_at_a_known_index_leaves_a_new_block_separate.c
#include <stdlib.h>
int *mk(void);
void first(int *a, int k) { a[k] = 0; int *m = mk(); free(m); }
void second(int *a, int k) { a[k] = 0; int *m = mk(); free(m); }
```

```click
verifying "a_write_at_a_known_index_leaves_a_new_block_separate.c";
extern int32* mk() {
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != 0;
}
void first(int32* a, int32 k) { owns a[0..2]; requires k == 0; ensures a[k] == 0; }
by { step_until(function.exit); close(); }
void second(int32* a, int32 k) { owns a[0..2]; requires k == 1; ensures a[k] == 0; }
by { step_until(function.exit); close(); }
```

```expect
pass
```
