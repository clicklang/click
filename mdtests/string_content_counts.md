# Sharing a pointer does not let a predicate forget a string's length

```click
import click::rust::str;
import click::rust::slice;

theorem different_counts(p: uint8[], s: Str) {
    requires str::equal(s, str::from_utf8_unchecked(slice::from_raw_parts(p, 1u64)));
    ensures str::equal(s, str::from_utf8_unchecked(slice::from_raw_parts(p, 2u64))) by {
        close();
    }
}
```

```expect
fail: could not establish
```
