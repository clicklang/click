# a byte offset product that wraps into its range is refused

`i * 4` wraps to 0, so `b + 0` would stay in the range. Only the overflow of
the multiplication refuses the read.

```c filename=a_byte_offset_product_that_wraps_into_its_range_is_refused.c
#include <stdint.h>

int32_t get(int32_t* q, int i) {
    char* b;
    b = (char*)(void*) q;
    return *(int32_t*)(void*)(b + i * 4);
}
```

```click
verifying "a_byte_offset_product_that_wraps_into_its_range_is_refused.c";

int32_t get(int32_t* q, int i) {
    requires i == 1073741824;
    views q[0..4];
    ensures result == q[i];
}
```

```expect
fail: `step()` requires proof excluding signed overflow
```
