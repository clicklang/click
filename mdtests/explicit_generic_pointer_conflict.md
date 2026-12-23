# A pointer does not supply a different enclosing parameter

```click
function ptr<T>(p: T*) -> T* { p }

theorem different<A, B>(p: A*, q: B*) {
    ensures ptr<B>(p) == q;
}
```

```expect
fail: type parameter `T` is both B and A
```
