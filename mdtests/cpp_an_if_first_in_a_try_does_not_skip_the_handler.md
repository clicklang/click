# An `if` first in a `try` does not skip the handler

`branch` enters the `try` to reach its first statement. The handler stays in
force after the join: when `h` throws, `f` returns 12 or 13.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(int t) { if (t != 0) { throw 7; } return 0; }

int f(int c, int d) {
    int i = 0;
    try {
        if (c != 0) { i = 2; } else { i = 3; }
        h(d);
    } catch (int e) {
        i = i + 10;
    }
    return i;
}
```

```click
verifying "f.cpp";

int32 h(int32 t) throws int32 {
    ensures t == 0;
    exceptional ensures t != 0;
}

int32 f(int32 c, int32 d) {
    ensures d != 0 implies result == 2 or result == 3;
} by {
    step();
    branch ensuring { fact i == 2 or i == 3; } {
        true => { step(); }
        false => { step(); }
    }
    outcomes {
        returned => { step_until(function.exit); close(); }
        threw(e) => { step_until(function.exit); close(); }
    }
}
```

```expect
fail: d != 0 implies result == 2 or result == 3
```
