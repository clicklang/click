# Distinct binders remain distinct through a generic call

```click
function keep<A>(a: A) -> A { a }
theorem different<T, U>(x: T) {
    let z: U = keep(x);
    ensures z == z;
}
```

```expect
fail: let binding `z` expects U
```
