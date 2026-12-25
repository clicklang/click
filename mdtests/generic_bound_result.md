# A typed let retains the caller's parameter on a generic result

```click
function first<A>(a: A, b: A) -> A { a }
function keep<U>(u: U) -> U { u }
theorem extracted<T>(x: T, y: T) {
    let z: T = first(x, y);
    let copied: T = keep<T>(z);
    ensures z == first<T>(x, y);
    ensures copied == keep(first(x, y));
    ensures z == x by { reveal(first(x, y)); close(); }
}
```

```expect
pass
```
