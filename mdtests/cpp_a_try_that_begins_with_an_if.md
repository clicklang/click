# A `try` that begins with an `if` or a loop

The proof stands at the `if` or the loop with no statement before it, and a
decided `if` takes the steps it takes anywhere else.

```cpp filename=first.cpp function=f;g;h;d profile=scalar_int32
int f(int k) {
    int r = 0;
    try {
        if (k > 0) { throw 1; }
        r = 2;
    }
    catch (int caught) { return caught; }
    return r;
}
int g(int k) {
    try {
        if (k > 0) { throw 1; }
    }
    catch (int caught) { return caught; }
    return 2;
}
int h(int k) {
    int r = 0;
    try {
        while (r < 3) { r = r + 1; }
    }
    catch (int caught) { return caught; }
    return r;
}
int d(int k) {
    int r = 0;
    try {
        if (r == 0) { r = 1; r = 2; }
        r = 3;
    }
    catch (int caught) { return caught; }
    return r;
}
```

```click
verifying "first.cpp";

int32 f(int32 k) {
    ensures k > 0 implies result == 1;
    ensures k <= 0 implies result == 2;
} by {
    step();
    branch {
        true => { finish(); step_until(function.exit); close(); }
        false => { finish(); step_until(function.exit); close(); }
    }
}
int32 g(int32 k) {
    ensures k > 0 implies result == 1;
    ensures k <= 0 implies result == 2;
}
int32 h(int32 k) {
    ensures result == 3;
} by {
    step();
    loop { invariant 0 <= r and r <= 3; decreases 3 - r; }
    step_until(function.exit);
    close();
}
int32 d(int32 k) {
    ensures result == 3;
} by {
    step();
    step();
    step();
    have after_first: r == 1 by { close(); }
    step();
    have after_second: r == 2 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
