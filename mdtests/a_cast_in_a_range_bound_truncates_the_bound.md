# A cast in a range bound truncates the bound

`bytes[0..length as int32]` is legal and means what it says: the range up to
the length truncated to 32 bits. `length <= 2147483647` says the truncation
changes nothing, so the range holds every byte below `length`. The C reads
`bytes[index]` at the 64-bit index, and `index < length` puts that byte in
the range. The index is compared as the integer it is, never narrowed.

Without the bound on `length` the read is refused, as
`a_cast_range_bound_must_be_shown_to_cover_the_read.md` shows.

```c filename=a_cast_in_a_range_bound_truncates_the_bound.c
unsigned char read(const unsigned char *bytes, unsigned long length, unsigned long index) {
    return bytes[index];
}
```

```click
verifying "a_cast_in_a_range_bound_truncates_the_bound.c";
uint8 read(const uint8* bytes, uint64 length, uint64 index) {
    requires length <= 2147483647u64;
    requires index < length;
    views bytes[0..length as int32];
    ensures result == bytes[index];
}
```

```expect
pass
```
