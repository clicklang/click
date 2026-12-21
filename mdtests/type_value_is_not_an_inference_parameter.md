# A term of type `type` does not supply a generic argument

```click
theorem hidden<T>(k: type) {
    ensures k == k by close();
}

theorem use_hidden() {
    ensures type(int32) == type(int32) by {
        apply(hidden(type(int32)));
        close();
    }
}
```

```expect
fail: cannot infer type argument T for theorem `hidden`
```
