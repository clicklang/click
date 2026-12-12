# An ambiguous loop binder names the call results it could take

The loop binder `a` names the function's one `tag(0)` instance. Each pass
hands it to `split`, which consumes it and produces two `tag(0)` instances
that the proof binds as `x` and `y`. At the back edge `a` could name either,
so the join refuses it, naming both by the names the call map gave them.

```c filename=loop_binder_ambiguous_call_results_are_named.c
void split(void) {}

int spin(int n) {
    int i;
    i = 0;
    while (i < n) {
        split();
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop_binder_ambiguous_call_results_are_named.c";

resource tag(k: int32) {
    field mark: int32;
}

void split() {
    consumes t: tag(0);
    produces u: tag(0);
    produces v: tag(0);
} by {
    unfold(t);
    let u = fold(tag(0), { mark: 1 });
    let v = fold(tag(0), { mark: 2 });
    step_until(function.exit);
    close();
}

int32 spin(int32 n) {
    requires n >= 0;
    owns a: tag(0);
} by {
    step();
    step();
    loop {
        owns a: tag(0);
        invariant i >= 0;
        invariant i <= n;

        initialize by close();
        maintain by {
            let { u: x, v: y } = step(split, { t: a });
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join: loop binder `a` matches 2 owned `tag` instances at its arguments; a loop binder must name exactly one (`x`, `y`). Use the intended enclosing binder
```
