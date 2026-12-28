# Rewrite mathematical differences in native pointer offsets

The equality is over mathematical integers. The pointer offset uses the
written machine operator, including when its operand is a read.

```click
theorem unsigned_offset(i: uint32*, x: uint32) {
    requires (x - 1u32) == 0u32;
    ensures i + (x - 1u32) == i by {
        rewrite((x - 1u32), 0u32);
        close();
    }
}

theorem signed_offset(i: int64*, x: int64) {
    requires (x - 1i64) == 0i64;
    ensures i + (x - 1i64) == i by {
        rewrite((x - 1i64), 0i64);
        close();
    }
}

theorem negative_literal_offset(i: int64*, x: int64) {
    requires (x - (-1i64)) == 0i64;
    ensures i + (x - (-1i64)) == i by {
        rewrite((x - (-1i64)), 0i64);
        close();
    }
}

theorem unsigned_read_offset(i: uint32*) {
    requires (i[0] - 1u32) == 0u32;
    ensures i + (i[0] - 1u32) == i by {
        rewrite((i[0] - 1u32), 0u32);
        close();
    }
}

theorem signed_read_offset(i: int64*) {
    requires (i[0] - 1i64) == 0i64;
    ensures i + (i[0] - 1i64) == i by {
        rewrite((i[0] - 1i64), 0i64);
        close();
    }
}
```

```expect
pass
```
