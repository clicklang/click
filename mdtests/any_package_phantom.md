# Only stored parameters need a bound

```click
spec enum Phantom<T> { Nothing, }
spec enum Outer<T> { Wrap(Phantom<T>), }
theorem phantom<T>(x: Outer<T>) {
    ensures tag(pack(x)) == type(Outer<T>);
}
```

```expect
pass
```
