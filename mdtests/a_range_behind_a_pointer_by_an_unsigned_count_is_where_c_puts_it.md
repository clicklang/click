# A range behind a pointer by an unsigned count is where C puts it

With `i == 1` both ranges are the one element before `p`, so they are not
separate.

```click
theorem same_element(p: int32*, i: uint32) {
    requires i == 1u32;
    ensures separate(memory((p - i)[0..1]), memory(p[-1..0]));
}
```

```expect
fail: could not establish `separate(memory((p - i)[0..1]), memory(p[-1..0]))`
```
