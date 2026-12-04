# A rewrite into a machine sum spells its native goal

`rewrite(color, 1)` substitutes into both sides of `(address(p) | color) ==
address(p) + color`. The kernel keeps a comparison whose operand is a
retained machine sum in its Integer form, while the spelling of the result,
`(address(p) | 1u64) == address(p) + 1u64`, lowers to the native `uint64`
comparison. The two are the same fact, and the rewritten goal now takes the
form its spelling lowers to. Before, it kept the Integer form, which no
spelling lowers to, so `deduce` read it as the claim `0` and missed it, and
`close()` refused it as a goal with no Click spelling.

```click quick-solve
theorem or_of_aligned_address_is_its_sum(p: struct node*, color: uint64) {
    requires aligned(p, 8);
    requires color == 1;
    ensures (address(p) | color) == address(p) + color by {
        rewrite(color, 1);
        deduce(aligned(p, 8));
    }
}

theorem rewritten_sum_alone(p: struct node*, color: uint64) {
    requires aligned(p, 8);
    requires color == 1;
    ensures (address(p) | 1u64) == address(p) + color by {
        rewrite(color, 1);
        deduce(aligned(p, 8));
    }
}
```

```expect
pass
```
