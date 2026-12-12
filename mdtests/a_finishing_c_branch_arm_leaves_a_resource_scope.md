# A finishing C branch arm can leave a resource scope

The early return proves the function's claim on its own path. The other
path restores its resource before the proof opens it again.

```c filename=scope_finish_continuation.c
int pick(int *p, int flag) {
    if (flag == 0) { return 7; }
    return 5;
}
```

```click
verifying "scope_finish_continuation.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag) {
    owns r: slot(p);
    ensures result == 5 or result == 7;
} by {
    with(r) {
        have flag == flag by close();
        branch ensuring { fact flag != 0; } {
            true => {
                finish();
                step();
            }
            false => {}
        }
    }
    with(r) {
        have flag != 0 by close();
    }
    step();
    close();
}
```

```expect
pass
```
