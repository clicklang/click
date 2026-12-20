# Reveal a function at entry after overwriting the memory it reads

```c filename=reveal_old.c
int replace_first(int *a) {
    int x = a[0];
    a[0] = 7;
    return x;
}
```

```click
verifying "reveal_old.c";

function head(a: int32[]) -> int32 {
    a[0u64]
}

int32 replace_first(int32 *a) {
    owns a[0..1];
    requires a[0] > 0;
    ensures result == at(function.entry, head(a));
} by {
    step_until(function.exit);
    have at(function.entry, head(a)) == at(function.entry, a[0u64]) by {
        reveal(old(head(a)));
        close();
    }
}
```

```expect
pass
```
