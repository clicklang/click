# Predicate array arguments name their states

The call postcondition reads `src` before the copy. A later state of
the same pointer must remain visibly distinct in the missing-fact report.
The call lowers that postcondition before its exit, so the report names
its reads at the call's `.effect` point.

```c filename=t.c
#include <string.h>
void copy_t(char *dst, const char *src) { memcpy(dst, src, 4); dst[4] = '\0'; }
```

```click
import click::bytes;
verifying "t.c";
void copy_t(char* dst, const char* src) {
    views src[0..4];
    owns dst[0..5];
    requires separate(memory(dst[0..5]), memory(src[0..4]));
    ensures bytes::equal(dst, 0u64, src, 0u64, 4u64);
} by {
    step();
    let copied = region(1).entry;
    step();
    have at(copied, bytes::equal(dst, 0u64, src, 0u64, 4u64)) by {
        close();
    }
}
```

```expect
fail: click::bytes::equal(at(statement(0).effect, dst), 0u64, at(statement(0).effect, src), 0u64, 4u64)
```
