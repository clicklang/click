# A type argument cannot override a theorem operand

```click
theorem reflexive<T>(value: T) {
    ensures value == value;
}

theorem bad(x: uint32) {
    ensures x == x by {
        apply(reflexive<int32>(x));
        close();
    }
}
```

```expect
fail: type parameter `T` is both int32 and uint32
```
