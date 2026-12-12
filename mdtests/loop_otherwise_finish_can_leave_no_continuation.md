# A finishing loop can leave no continuation

```c filename=loop_otherwise_finish.c
int finish_from_guard(int flag) {
    while (0)
        break;
    return flag;
}
```

```click
verifying "loop_otherwise_finish.c";

int32 finish_from_guard(int32 flag) {
    ensures result == flag;
} by {
    loop {
        decreases 0;
        otherwise {
            finish();
            step();
            close();
        }
    }
    have false by close();
}
```

```expect
fail: the loop's finishing guard leaves no continuation for this tactic
```
