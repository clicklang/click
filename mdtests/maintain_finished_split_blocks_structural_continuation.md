# A nested finishing split in maintain blocks a structural continuation

```c filename=guard.c
int f(int x) {
    int r = 0;
    for (int i = 0; i < 2; i++) {
        if (x > 5) { r = 1; } else { r = 2; }
    }
    return r;
}
```

```click
verifying "guard.c";

int32 f(int32 x) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        maintain by {
            if x > 7 {
                finish();
            } else {
                if x > 3 {
                    finish();
                } else {
                    finish();
                }
            }
            branch { true => {} false => {} }
        }
    }
}
```

```expect
fail: no `if` arm reaches the continuation
```
