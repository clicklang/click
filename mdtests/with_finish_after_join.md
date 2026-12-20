# A later split inside with can finish after an earlier join

```c filename=scope_finish_continuation.c
int pick(int *p, int flag, int z) {
    return 5;
}
```

```click
verifying "scope_finish_continuation.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag, int32 z) {
    owns r: slot(p);
    ensures result == 5;
} by {
    if z == 0 {
        finish();
        step();
        close();
    } else {
        with(r) {
            if z == 1 {} else {}
            if flag == 0 {
                finish();
                step();
            } else {}
        }
        with(r) {
            have flag != 0 by close();
        }
        step();
        close();
    }
}
```

```expect
pass
```
