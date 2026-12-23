# A pointer's abstract element can be passed on to a generic call

```click
function ptr<T>(p: T*) -> T* { p }
function identity<U>(x: U) -> U { x }

theorem keep<A>(p: A*) {
    ensures ptr<A>(p) == p by {
        reveal(ptr<A>(p));
        close();
    }
}

theorem forward<T>(p: T*) {
    ensures ptr<T>(p) == ptr(p);
    ensures ptr(p) == p by {
        apply(keep<T>(p));
        close();
    }
    ensures identity<T*>(p) == p by {
        reveal(identity<T*>(p));
        close();
    }
}

theorem concrete(p: uint8*) {
    ensures ptr<uint8>(p) == p by {
        apply(forward<uint8>(p));
        close();
    }
}
```

```expect
pass
```
