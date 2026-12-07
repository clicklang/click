# A memory read in an `int64` reading of an unsigned word is refused by name

`(w + x) as int64` reads an unsigned 64-bit word at the signed format of the
same width. A native comparison of that reading needs an `int64` carrier for
the word, and the `int64` carrier admits a memory read only once checked
execution has registered its load. A read written in the proposition, such as
`load<uint8>(s as (uint8 *))` here, has none, so the reading has no carrier
yet. Lowering refuses the comparison by naming that construct instead of
failing inside the export.

The same comparison without the `int64` reading, `w == w + (..) as uint64`,
lowers, and `close()` reports its own result.

```click
theorem t(s: uint8[], w: uint64) {
    ensures w == ((w + ((load<uint8>((s as (uint8 *))) as int32 - 48) as int32) as uint64) as int64) by {
        close();
    }
}
```

```expect
fail: a memory read inside an `int64` reading of an unsigned word is not supported yet
```
