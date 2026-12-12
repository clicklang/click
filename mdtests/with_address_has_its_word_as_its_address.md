# `with_address` has its word as its address

`with_address(p, word)` is the pointer with `p`'s provenance, bounds and
type at address `word`: reading its address gives the word back.

```click
theorem with_address_reads_its_word(p: int32*, word: uint64) {
    ensures address(with_address(p, word)) == word;
}
```

```expect
pass
```
