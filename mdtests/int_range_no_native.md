# A bare range proof cannot select a machine context

```click
function bad<T: IntRange>() -> T { (1 : T) }
```

```expect
fail: requires the bound
```
