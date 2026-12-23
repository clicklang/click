# A recursive function of a slice changes with the bytes

The recursive calls read the state the outer call reads.

```c filename=a_recursive_function_of_a_slice_changes_with_the_bytes.c
void w(unsigned char *p) { p[0] = 1; }
```

```click
import click::rust::slice;
verifying "a_recursive_function_of_a_slice_changes_with_the_bytes.c";

function head(s: Slice<uint8>) -> uint8 { slice::as_ptr(s)[0] }

function heads(s: Slice<uint8>, n: int32) -> Integer decreases n {
    if n <= 0 { 0 } else { heads(s, n - 1) + to_integer(slice::as_ptr(s)[0]) }
}

void w(uint8* p) {
    owns p[0..2];
    requires heads(slice::from_raw_parts(p, 2u64), 3) == 21;
    ensures heads(slice::from_raw_parts(p, 2u64), 3) == 21;
}
```

```expect
fail: `ensures heads(
```
