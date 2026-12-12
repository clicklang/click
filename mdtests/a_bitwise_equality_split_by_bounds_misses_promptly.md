# A bitwise equality split by bounds misses promptly

Splitting an equality into two bounds opens each bound with only the fast
path for its lowering requirements. Proving them with `close()` split the same
equality again without end, and the run overflowed its stack. Now `close()`
misses with an ordinary refusal: the identity is not a stated fact here, and
this test pins that the miss is prompt, not that it must stay unproved.

```c filename=tag.c
unsigned long blacken(unsigned long word) { return word + 1; }
```

```click
verifying "tag.c";
unsigned long blacken(unsigned long word) {
    requires (word & 1) == 0;
    ensures (result & ~3) == (old(word) & ~3);
} by {
    have ((word + 1u64) & ~3) == (word & ~3) by close();
    step_until(function.exit);
}
```

```expect
fail: could not establish `((word + 1u64) & ~3) == (word & ~3)`
```
