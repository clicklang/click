# `direct_constant_element_index` wraps at 32 bits (lane 8; the fix is neither compiled nor tested)

In src/kernel/memory_history.rs, replace the `let bytes = …?;` statement with:

```rust
    // Exact in `i64`: the 32-bit distance wraps past 2 GiB and would place
    // an element of the range outside it.
    let bytes = crate::kernel::reasoning::exact_constant_byte_shift(pointer, base)?;
```

`exact_constant_byte_shift` (reasoning/memory_resolution.rs) needs `pub(in crate::kernel)` and a re-export in reasoning.rs.
Test: with elements of 4 bytes, base/access/index (-4, 2^31 - 4, 2^29), (4, -2^31, -2^29 - 1), (-4, 16, 5); the first two fail today.
Only diagnostics are known to use the wrong answer.
