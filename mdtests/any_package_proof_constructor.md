# Querying a constructor in a proof checks the field count

```click
theorem missing_tail() {
    ensures 1 == 1 by {
        have type_of(List<int32>::Cons(1)) == type(List<int32>);
        close();
    }
}
```

```expect
fail: expects 2 argument(s), got 1
```
