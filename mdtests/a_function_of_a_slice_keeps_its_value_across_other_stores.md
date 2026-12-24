# A function of a slice keeps its value across stores elsewhere

A store to other owned memory and a call framed off the slice leave the call
unchanged, and `old` names its entry value after a store to the slice.

```c filename=a_function_of_a_slice_keeps_its_value_across_other_stores.c
void other(int *r) { r[0] = 1; }
void apart(unsigned char *p, int *r) { r[0] = 2; other(r); }
void w(unsigned char *p) { p[0] = 1; }
```

```click
import click::rust::slice;
verifying "a_function_of_a_slice_keeps_its_value_across_other_stores.c";

function head(s: Slice<uint8>) -> uint8 { slice::as_ptr(s)[0] }

void other(int32* r) {
    owns r[0..1];
    ensures r[0] == 1;
}

void apart(uint8* p, int32* r) {
    views p[0..2];
    owns r[0..1];
    requires head(slice::from_raw_parts(p, 2u64)) == 7u8;
    ensures head(slice::from_raw_parts(p, 2u64)) == 7u8;
}

void w(uint8* p) {
    owns p[0..2];
    requires head(slice::from_raw_parts(p, 2u64)) == 7u8;
    ensures old(head(slice::from_raw_parts(p, 2u64))) == 7u8;
    ensures head(slice::from_raw_parts(p, 2u64)) == 1u8;
} by {
    step_until(function.exit);
    reveal(head(slice::from_raw_parts(p, 2u64)));
    close();
}
```

```expect
pass
```
