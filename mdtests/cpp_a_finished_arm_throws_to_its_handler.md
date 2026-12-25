# A finished arm throws to its handler

After `finish()` the arm holds the handler's frame, and the `throw` goes on there.

```cpp filename=caught.cpp function=f profile=scalar_int32
int f(int p) {
    int x = 0;
    try {
        x = 3;
        if (p != 0) { throw 1; }
    }
    catch (int caught) { return caught; }
    return 2;
}
```

```click
verifying "caught.cpp";

int32 f(int32 p) {
    ensures p != 0 implies result == 1;
    ensures p == 0 implies result == 2;
} by {
    step();
    step();
    branch {
        true => { finish(); step_until(function.exit); close(); }
        false => { finish(); step_until(function.exit); close(); }
    }
}
```

```expect
pass
```
