# User instances cannot grant signed arithmetic

```click
instance intn<uint32> {}
```

```expect
fail: cannot declare an instance of built-in bound
```
