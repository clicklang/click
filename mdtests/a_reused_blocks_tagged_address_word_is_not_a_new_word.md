# A reused block's tagged address word is not a new word

Two address words with the same tag are equal exactly when the addresses are.
`malloc` may give the second block the storage `free` returned, so the blocks
do not decide that. Previously `reuse` proved `result == 0`.

```c filename=a_reused_blocks_tagged_address_word_is_not_a_new_word.c
#include <stdint.h>
#include <stdlib.h>
int reuse(void) {
    int *p = malloc(16);
    if (!p) return 0;
    uintptr_t x = (uintptr_t)p | 1;
    free(p);
    int *q = malloc(16);
    if (!q) return 0;
    uintptr_t y = (uintptr_t)q | 1;
    free(q);
    if (x == y) return 7;
    return 0;
}
```

```click
verifying "a_reused_blocks_tagged_address_word_is_not_a_new_word.c";

int32 reuse() {
    ensures result == 0;
}
```

```expect
fail: using an integer made from a pointer with another integer requires the pointer to be live or null
```
