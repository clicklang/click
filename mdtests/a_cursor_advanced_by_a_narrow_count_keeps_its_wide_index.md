# A cursor advanced by a narrow count keeps its wide index

`in + 6` is also `(b->data + k) + n`, whose complete index `r` is in bounds.
The equal `6 + k` ends in a wide index that is not the complete one, and must
not stand in for it when the bounds of `in += n` are checked.

```c filename=advance.c
struct buf { unsigned char *data; unsigned long len; };
int f(struct buf *b, unsigned long k, unsigned char n) {
    unsigned char *in = b->data + k;
    in += n;
    return 0;
}
```

```click
import click::integer;
verifying "advance.c";
int32 f(struct buf* b, uint64 k, uint8 n) {
    requires n == 6u8;
    views b->data;
    views b->len;
    let len = b->len;
    views b->data[0u64..len];
    requires k < len;
    requires k + 6u64 < len;
} by {
    step_until(statement(1).entry);
    apply(integer::uint8_pointer_add_associate_uint64(b->data, k, (n as uint64)));
    have exists (r: uint64) { r == k + (n as uint64) } by { witness(k + (n as uint64)); close(); }
    let r = obtain(exists (r: uint64) { r == k + (n as uint64) });
    have r < b->len by { close(); }
    have in + (n as int32) == b->data + r by {
        have in + 6 == b->data + r by { close(); }
        close();
    }
}
```

```expect
pass
```
