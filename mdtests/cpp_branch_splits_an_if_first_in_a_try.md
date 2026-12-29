# `branch` splits an `if` that is the first statement of a `try`

The frontier stands at the `try`, and no statement runs between it and the
`if` its body starts with. `branch` enters the `try`, joins the arms, and the
throw after them still reaches the handler.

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
    ensures d == 0 implies result == 2 or result == 3;
    ensures d != 0 implies result == 12 or result == 13;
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
pass
```
