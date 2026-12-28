# `branch` splits an `if` that starts a handler

The throw has bound `e`, and `branch` stands at the handler's first statement. The
joined arms go on to the `if` after the `try`, past the end of `e`'s lifetime.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(int t) { if (t != 0) { throw 7; } return 0; }

int f(int c) {
    int y = 0;
    try {
        h(c);
        y = 2;
    } catch (int e) {
        if (c == 7) { y = 3; } else { y = 4; }
    }
    if (y == 2) { y = 5; }
    return y;
}
```

```click
verifying "f.cpp";

int32 h(int32 t) throws int32 {
    ensures t == 0;
    exceptional ensures t != 0;
}

int32 f(int32 c) {
    ensures c == 0 implies result == 5;
    ensures c != 0 implies result >= 3;
} by {
    step();
    outcomes {
        returned => {
            step();
            branch { true => { step(); } false => {} }
            step_until(function.exit);
            close();
        }
        threw(e) => {
            branch ensuring { fact y >= 3; } {
                true => { step(); }
                false => { step(); }
            }
            step();
            branch { true => { step(); } false => {} }
            step_until(function.exit);
            close();
        }
    }
}
```

```expect
pass
```
