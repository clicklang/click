# The order and signedness of phantom parameters survive proof reuse

```click
function pick<T, U>() -> type { type(T) }

theorem choose<T, U>() {
    ensures pick<T, U>() == type(T) by {
        reveal(pick<T, U>());
        close();
    }
}

theorem forward() {
    ensures pick<int32, uint32>() != pick<uint32, int32>() by {
        apply(choose<int32, uint32>());
        apply(choose<uint32, int32>());
        close();
    }
}

theorem backward() {
    ensures pick<uint32, int32>() != pick<int32, uint32>() by {
        apply(choose<uint32, int32>());
        apply(choose<int32, uint32>());
        close();
    }
}
```

```expect
pass
```
