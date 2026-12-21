# A package preserves the pointer value

```click
function recover_pointer(a: any, fallback: int32*) -> int32* {
    match a {
        pack<int32*>(x) => x,
        _ => fallback,
    }
}
theorem pointer_value(p: int32*, q: int32*) {
    ensures type_of(p[0]) == type(int32);
    ensures type_of(*p) == type(int32);
    ensures tag(pack(p)) == type(int32*);
    ensures recover_pointer(pack(p), q) == p by {
        reveal(recover_pointer(pack(p), q));
        close();
    }
}
```

```expect
pass
```
