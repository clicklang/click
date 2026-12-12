# `with_address` at another word is another pointer

`with_address(p, word)` claims nothing that relates `word` to `p`'s own
address, so it is not `p` itself.

```click
theorem with_address_is_not_its_pointer(p: int32*, word: uint64) {
    ensures with_address(p, word) == p;
}
```

```expect
fail: could not establish `with_address(p, word) == p`
```
