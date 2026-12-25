# An endless loop on a refuted path still needs a measure

`spin(3)` never returns. Its loop's invariant contradicts the loop's exit, so
the arm that proves the loop for `n == 3` is refuted right after it. The loop
was still summarized, and it has no `decreases`, so nothing shows that `spin`
returns. Without that, `top` would verify `0 == 1`.

```c filename=spin.c
int spin(int n) {
    if (n == 3) {
        while (n == 3) {
        }
    }
    return n;
}

int top(void) {
    return spin(3);
}
```

```click
verifying "spin.c";

int32 spin(int32 n) {
    ensures n != 3;
} by {
    branch {
        true => { loop { invariant n == 3; } }
        false => { }
    }
}

int32 top() {
    ensures 0 == 1;
}
```

```expect
fail: could not certify termination for `spin`
```
