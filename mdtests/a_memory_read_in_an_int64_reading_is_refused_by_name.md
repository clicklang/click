# A memory read in an `int64` reading of an unsigned word lowers cleanly

`(w + x) as int64` reads an unsigned 64-bit word at the signed format of the
same width. Keeping the retained word32 cast root across `load<uint8>(...) as int32`
preserves its registered read slot, so the comparison lowers cleanly and `close()`
reports its own result rather than failing inside export or refusing lowering.

```click
theorem t(s: uint8[], w: uint64) {
    ensures w == ((w + ((load<uint8>((s as (uint8 *))) as int32 - 48) as int32) as uint64) as int64) by {
        close();
    }
}
```

```expect
fail: could not establish
```
