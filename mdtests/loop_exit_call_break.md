# An early break does not earn the ticket

The guard can fail after a successful call, but cancellation can also
leave the loop after a call that returned zero. The guard proof applies
only to the first way out.

```c filename=loop_exit_call_break.c
int take(void);
void wait_for_one(int cancel) {
    while (!take()) {
        if (cancel) break;
    }
}
```

```click
verifying "loop_exit_call_break.c";

abstract resource ticket();

extern int32 take() {
    ensures result >= 0;
    ensures result == 0 or result == 1;
    produces result of ticket();
}

void wait_for_one(int32 cancel) diverges {
    produces ticket();
} by {
    loop diverges {
        initialize by close();
        maintain by {
            step();
        }
        otherwise {
            have statement(0).call(take, 0).result == 1 by close();
        }
    }
    step();
    close();
}
```

```expect
fail: missing resource fact `owns ticket()`
```
