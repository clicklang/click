# A `match` widened inside a 64-bit operation is refused by name

An `int`-valued `match` that is an operand of a `uint64` operation is
widened to `uint64`: `w & (match c { .. })` is `w & (match c { .. } as
uint64)`. A native comparison needs a carrier for that operation's word, and
the written word of a `match` is carried only at `uint64`, so the widened
`int32` match has none yet. Lowering refuses the comparison by naming that
construct instead of failing inside the export.

The same refusal stops a search step that would unfold an `int`-valued
definition into this shape, such as `color_bit(c)` in `w & color_bit(c)`:
the step is refused, and the search reports its own result.

```click
spec enum Color { Red, Black }

theorem masked_color_bit(w: uint64, c: Color) {
    ensures (w & (match c { Color::Red => 0, Color::Black => 1, })) ==
        (match c { Color::Red => 0, Color::Black => 1, }) by {
        close();
    }
}
```

```expect
fail: a `match` widened inside a 64-bit operation is not supported yet
```
