# Opening one generic instance cannot prove a claim about another

```click
function kind<T>() -> type { type(T) }

theorem wrong() {
    ensures kind<uint32>() == type(int32) by {
        reveal(kind<int32>());
        close();
    }
}
```

```expect
fail: `close()` failed
```
