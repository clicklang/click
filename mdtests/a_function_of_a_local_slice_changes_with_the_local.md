# A function of a slice over a local changes with the local

The proof opens the call while `x` is 7. After the store the call is another
value.

```c filename=a_function_of_a_local_slice_changes_with_the_local.c
int w(void) { unsigned char x = 7; unsigned char *q = &x; q[0] = 1; return x; }
```

```click
import click::rust::slice;
verifying "a_function_of_a_local_slice_changes_with_the_local.c";

function head(s: Slice<uint8>) -> uint8 { slice::as_ptr(s)[0] }

int32 w() {
    ensures 0 == 1;
} by {
    step();
    step();
    step();
    step();
    have head(slice::from_raw_parts(&x, 1u64)) == 7u8 by {
        reveal(head(slice::from_raw_parts(&x, 1u64)));
        close();
    }
    step();
    have head(slice::from_raw_parts(&x, 1u64)) == 7u8 by { close(); }
    have head(slice::from_raw_parts(&x, 1u64)) == 1u8 by {
        reveal(head(slice::from_raw_parts(&x, 1u64)));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `head(
```
