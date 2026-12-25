# A `try` that begins with an `if` can still throw

The `throw` skips the assignment, so `r` is not always two.

```cpp filename=first.cpp function=f profile=scalar_int32
int f(int k) {
    int r = 0;
    try {
        if (k > 0) { throw 1; }
        r = 2;
    }
    catch (int caught) { return r; }
    return r;
}
```

```click
verifying "first.cpp";

int32 f(int32 k) {
    ensures result == 2;
} by {
    step();
    branch {
        true => { finish(); step_until(function.exit); close(); }
        false => { finish(); step_until(function.exit); close(); }
    }
}
```

```expect
fail: `ensures result == 2` failed
```
