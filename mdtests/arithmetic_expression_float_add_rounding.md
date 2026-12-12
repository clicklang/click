# Adding a float literal can round distinct inputs to the same endpoint

```click
theorem rounded(x: float) {
    requires x > float32_from_bits(0);
    ensures x + float32_from_bits(0x3f800000) > float32_from_bits(0x3f800000) by {
        deduce(x > float32_from_bits(0));
    }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
