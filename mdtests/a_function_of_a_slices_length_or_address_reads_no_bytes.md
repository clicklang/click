# A function of a slice's length or address reads no bytes

`slice::len`, `slice::as_ptr` and `slice::subslice` have no body, and each
reads only the slice value. A Click function over them keeps its value across
a store to the slice's own bytes, and it is a pure function.

```c filename=a_function_of_a_slices_length_or_address_reads_no_bytes.c
unsigned char put(unsigned char p[], unsigned long n) {
    p[0] = 9;
    return p[1];
}
```

```click
verifying "a_function_of_a_slices_length_or_address_reads_no_bytes.c";
import click::rust::slice;

function half(s: Slice<uint8>) -> Slice<uint8> {
    slice::subslice(s, 1u64, slice::len(s))
}
function width(s: Slice<uint8>) -> uint64 { slice::len(half(s)) }

uint8 put(uint8 p[], uint64 n) {
    owns p[0..n];
    requires n == 4u64;
    ensures width(slice::from_raw_parts(p, n)) == old(width(slice::from_raw_parts(p, n)));
    ensures slice::as_ptr(half(slice::from_raw_parts(p, n))) == p + 1;
} by {
    step_until(function.exit);
    have width(slice::from_raw_parts(p, n)) == old(width(slice::from_raw_parts(p, n)));
    have slice::as_ptr(half(slice::from_raw_parts(p, n))) == p + 1 by {
        reveal(half(slice::from_raw_parts(p, n)));
        close();
    }
    close();
}
```

```expect
pass
```
