# Retyping arbitrary bytes cannot supply Rust's UTF-8 invariant

A pure string slice expression can come from an unchecked conversion.
Only the modeled Rust core calls supply the validity guarantee.

```click
import click::utf8;
import click::rust::str;

theorem unchecked(bytes: Slice<uint8>) {
    ensures utf8::valid(str::as_ptr(str::from_utf8_unchecked(bytes)), str::len(str::from_utf8_unchecked(bytes))) by {
        close();
    }
}
```

```expect
fail: could not establish
```
