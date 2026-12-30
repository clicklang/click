# A `_Bool` global with a known byte has no other value

The byte of `flag` is 1, so the result is 1 and the claim that it is 0 is
refused as an ordinary unproved claim, not as an internal error.

```c filename=known_byte.c
_Bool flag;

unsigned long as_unsigned_long(void) { return flag; }
```

```click
verifying "known_byte.c";

uint64 as_unsigned_long() {
    views flag;
    requires (&flag as (uint8 *))[0] == 1u8;
    ensures result == (0 as uint64);
}
```

```expect
fail: `ensures result == (0 as uint64)` failed
```
