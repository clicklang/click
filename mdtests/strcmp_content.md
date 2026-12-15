# strcmp stops at the first zero

```c filename=compare.c
#include <string.h>
int after_zero(void) { return strcmp("a\0b", "a\0c"); }
int different_length(void) { return strcmp("a", "ab"); }
int empty(void) { return strcmp("", ""); }
```

```click
import click::bytes;
verifying "compare.c";
int32 after_zero() {
    ensures result == 0;
} by {
    let { result: cmp } = step(strcmp);
    have bytes::same_content((after_zero.string_literal(0) as (const uint8 *)), 1u64, (after_zero.string_literal(1) as (const uint8 *)), 1u64) by {
        reveal(bytes::same_content((after_zero.string_literal(0) as (const uint8 *)), 1u64, (after_zero.string_literal(1) as (const uint8 *)), 1u64));
        reveal(bytes::equal((after_zero.string_literal(0) as (const uint8 *)), 0u64, (after_zero.string_literal(1) as (const uint8 *)), 0u64, 1u64));
        close();
    }
    have cmp == 0 by { close(); }
}
int32 different_length() {
    ensures result != 0;
} by {
    let { result: cmp } = step(strcmp);
    have cmp != 0 by {
        if cmp == 0 {
            apply(bytes::same_content_length((different_length.string_literal(0) as (const uint8 *)), 1u64, (different_length.string_literal(1) as (const uint8 *)), 2u64));
            close();
        } else { close(); }
    }
}
int32 empty() {
    ensures result == 0;
} by {
    let { result: cmp } = step(strcmp);
    have bytes::same_content((empty.string_literal(0) as (const uint8 *)), 0u64, (empty.string_literal(1) as (const uint8 *)), 0u64) by {
        reveal(bytes::same_content((empty.string_literal(0) as (const uint8 *)), 0u64, (empty.string_literal(1) as (const uint8 *)), 0u64));
        reveal(bytes::equal((empty.string_literal(0) as (const uint8 *)), 0u64, (empty.string_literal(1) as (const uint8 *)), 0u64, 0u64));
        close();
    }
    have cmp == 0 by { close(); }
}
```

```expect
pass
```
