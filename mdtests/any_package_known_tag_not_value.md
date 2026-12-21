# A type observation alone cannot identify the payload

```click
theorem guessed(a: any, i: int32) {
    requires tag(a) == type(int32);
    ensures unpack<int32>(a) == Option<int32>::Some(i);
}
```

```expect
fail: could not establish
```
