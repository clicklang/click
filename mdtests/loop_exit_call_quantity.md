# The final guard call supplies one ticket

Each failed attempt produces zero tickets. The loop can return only
when the call produces one. The quantity uses the result of that call,
so the exit must keep the fact about it even without an explicit export.

```c filename=loop_exit_call_quantity.c
int take(void);
void wait_for_one(void) {
    while (!take()) {
    }
}
```

```click
verifying "loop_exit_call_quantity.c";

abstract resource ticket();

extern int32 take() {
    ensures result >= 0;
    ensures result == 0 or result == 1;
    produces result of ticket();
}

void wait_for_one() diverges {
    produces ticket();
} by {
    loop diverges {
        initialize by close();
        maintain by {
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
