# A function of a slice changes with the bytes

The body reads through the slice, so the call at entry and the call at exit are
two values.

```c filename=a_function_of_a_slice_changes_with_the_bytes.c
void w(unsigned char *p) { p[0] = 1; }
```

```click
import click::rust::slice;
verifying "a_function_of_a_slice_changes_with_the_bytes.c";

function head(s: Slice<uint8>) -> uint8 { slice::as_ptr(s)[0] }

void w(uint8* p) {
    owns p[0..2];
    ensures old(head(slice::from_raw_parts(p, 2u64))) == head(slice::from_raw_parts(p, 2u64));
}
```

```expect
fail: `ensures old(head(
```
