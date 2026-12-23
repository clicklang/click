# A loop cannot hide a global write in its last pass

Only the pass that leaves the loop writes `g`, and `h` owns nothing. If `h`
verified, `f` could prove it returns 1. It returns 7.

```c filename=a_loop_cannot_hide_a_global_write_in_its_last_pass.c
int32 g = 1;

void h(void) {
    int32 i;
    i = 0;
    while (i < 2) {
        if (i == 1) {
            g = 7;
        }
        i = i + 1;
    }
}

int32 f(void) {
    g = 1;
    h();
    return g;
}
```

```click
verifying "a_loop_cannot_hide_a_global_write_in_its_last_pass.c";

void h() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}

int32 f() {
    owns g;
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns g[0..1]`
```
