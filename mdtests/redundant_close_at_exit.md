# A closer cannot run out of contract goals and silently succeed

```c filename=empty.c
int32 empty(void) { return 0; }
```

```click
verifying "empty.c";

int32 empty() {
    ensures result == 0;
} by {
    step_until(function.exit);
    close();
    close();
    close();
    close();
    close();
}
```

```expect
fail: `close` has no goal to close
```
