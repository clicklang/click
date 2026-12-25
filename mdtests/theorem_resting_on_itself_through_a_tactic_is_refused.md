# A theorem may not rest on itself through a tactic

`lift` needs `Wrong(callback)`, which tactic `assumed` gives it by applying
`lift`. Accepting the pair would prove `0 == 1` for `top`, which returns `x`.

```c filename=theorem_resting_on_itself_through_a_tactic_is_refused.c
int f(int x) { return x; }
int use(int (*g)(int), int x) { return g(x); }
int top(int x) { return use(f, x); }
```

```click
verifying "theorem_resting_on_itself_through_a_tactic_is_refused.c";

contract int32 Same(int32 x) { ensures result == x; }
contract int32 Wrong(int32 x) { ensures 0 == 1; }

theorem lift(callback: int32 (*)(int32)) executes callback(int32 x) {
    requires Same(callback);
    ensures Wrong(callback) by {
        assumed(callback);
        step(Wrong);
        close();
    }
}

tactic assumed(callback: int32 (*)(int32)) {
    requires Same(callback);
    ensures Wrong(callback);
} by {
    apply(lift(callback));
}

int32 f(int32 x) { ensures result == x; }

int32 use(int32 (*g)(int32), int32 x) {
    requires Wrong(g);
    ensures 0 == 1;
}

int32 top(int32 x) {
    ensures 0 == 1;
} by {
    assumed(&f);
    step_until(function.exit);
    close();
}
```

```expect
fail: circular theorem justification: lift -> assumed -> lift
```
