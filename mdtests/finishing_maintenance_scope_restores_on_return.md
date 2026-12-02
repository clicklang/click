# A scoped iteration also restores its resource on return

```c filename=finish_or_break_in_scope.c
int finish_or_break_in_scope(int *p, int n, int flag) {
    while (n > 0) {
        if (flag == 0) {
            return n;
        } else {
            n = 0;
        }
    }
    return n;
}
```

```click
verifying "finish_or_break_in_scope.c";
resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}
int32 finish_or_break_in_scope(int32* p, int32 n, int32 flag) {
    owns r: slot(p);
    requires n >= 0;
    ensures result >= 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            with(r) {
                branch {
                    true => { step(); }
                    false => { finish(); step(); }
                }
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```
