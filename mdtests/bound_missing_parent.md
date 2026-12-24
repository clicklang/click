# A child instance must supply its parent even before the first call

```click
bound Labeled<T> {}
bound Indexed<T> extends Labeled<T> {}
instance Indexed<int32> {}
```

```expect
fail: no instance of `Labeled`
```
