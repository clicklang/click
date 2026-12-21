# A static query cannot hide an ill-typed tag

```click
theorem bad() {
    ensures type_of(tag(0)) == type(type);
}
```

```expect
fail: expected an any package
```
