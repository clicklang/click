# A bound alone does not give a predicate a definition

```click
bound Release<T> { predicate allowed(value: T); }

theorem bad<T: Release>(x: T) {
    ensures Release::allowed(x) by {
        reveal(Release::allowed(x));
        close();
    }
}
```

```expect
fail: is abstract
```
