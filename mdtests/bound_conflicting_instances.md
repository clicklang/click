# C integer aliases have a single logical instance

```click
bound Labeled<T> {}
instance Labeled<int> {}
instance Labeled<int32> {}
```

```expect
fail: conflicting instances of `Labeled<int32>`
```
