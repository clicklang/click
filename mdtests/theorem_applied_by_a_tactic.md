# A tactic may apply a theorem that does not rest on it

`weakened` applies `lift`, whose proof uses another tactic, `noted`.

```c filename=theorem_applied_by_a_tactic.c
int f(int x) { return x; }
int use(int (*g)(int), int x) { return g(x); }
int top(int x) { return use(f, x); }
```

```click
verifying "theorem_applied_by_a_tactic.c";

contract int32 Same(int32 x) { ensures result == x; }
contract int32 AtLeast(int32 x) { ensures result >= x; }

tactic noted(callback: int32 (*)(int32)) {
    requires Same(callback);
    ensures Same(callback);
} by { have Same(callback) by close(); }

theorem lift(callback: int32 (*)(int32)) executes callback(int32 x) {
    requires Same(callback);
    ensures AtLeast(callback) by {
        noted(callback);
        step(Same);
        close();
    }
}

tactic weakened(callback: int32 (*)(int32)) {
    requires Same(callback);
    ensures AtLeast(callback);
} by {
    apply(lift(callback));
}

int32 f(int32 x) { ensures result == x; }

int32 use(int32 (*g)(int32), int32 x) {
    requires AtLeast(g);
    ensures result >= x;
}

int32 top(int32 x) {
    ensures result >= x;
} by {
    weakened(&f);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
