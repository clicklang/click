# A function using a slice's length changes with the bytes it also reads

`width` reads no bytes, so it is the same before and after the store. `last`
calls it and also reads an element, so its two calls are two values.

```c filename=a_function_using_a_slices_length_changes_with_the_bytes.c
void w(unsigned char *p) { p[1] = 1; }
```

```click
import click::rust::slice;
verifying "a_function_using_a_slices_length_changes_with_the_bytes.c";

function width(s: Slice<uint8>) -> uint64 { slice::len(s) }
function last(s: Slice<uint8>) -> uint8 {
    if width(s) == 2u64 { slice::as_ptr(s)[1] } else { 0u8 }
}

void w(uint8* p) {
    owns p[0..2];
    ensures old(width(slice::from_raw_parts(p, 2u64))) == width(slice::from_raw_parts(p, 2u64));
    ensures old(last(slice::from_raw_parts(p, 2u64))) == last(slice::from_raw_parts(p, 2u64));
}
```

```expect
fail: `ensures old(last(
```
