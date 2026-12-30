# A literal pointer distance past the limit is refused

The offsets are literals, and the pointers are 10^19 bytes apart, more than
`ptrdiff_t` counts. The claim is false, as it is for offsets known by an
equation, so the refusal names it.

```click
theorem too_far(p: uint8*) {
    requires p != 0;
    ensures defined((p + 5000000000000000000i64) - (p + (-5000000000000000000i64))) by { close(); }
}
```

```expect
fail: could not establish `defined((p + 5000000000000000000i64 - (p + -5000000000000000000i64)))`
```
