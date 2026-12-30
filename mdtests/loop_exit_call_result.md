# The loop exit interface can name the final guard call

The guard proof, the exit interface and the proof after the loop all use
the same recorded result. The call may have returned zero on earlier passes.

```c filename=loop_exit_call_result.c
int take(void);
void wait_for_one(void) {
    while (!take()) {
    }
}
```

```click
verifying "loop_exit_call_result.c";

extern int32 take() {
    ensures result == 0 or result == 1;
}

void wait_for_one() diverges {
    ensures true;
} by {
    loop diverges ensuring { fact statement(0).call(take, 0).result == 1; } {
        initialize by close();
        maintain by {
            step();
        }
        otherwise {
            have statement(0).call(take, 0).result == 1 by close();
        }
    }
    have statement(0).call(take, 0).result == 1 by close();
    step();
    close();
}
```

```expect
pass
```
