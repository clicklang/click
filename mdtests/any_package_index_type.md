# An unevaluated subscript requires an integer index

```click
theorem bad_index(p: int32*, i: int32) {
    ensures type_of(p[pack(i)]) == type(int32);
}
```

```expect
fail: a subscript requires an integer index
```
