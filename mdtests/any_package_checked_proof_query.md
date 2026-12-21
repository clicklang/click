# A query in a proof still checks argument types

```click
function identity(i: int32) -> int32 { i }

theorem wrong() {
    ensures 1 == 1 by {
        have type_of(identity(List<int32>::Nil)) == type(int32);
        close();
    }
}
```

```expect
fail: expects int32, got List<int32>
```
