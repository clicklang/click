# Call payloads in outcome arms

A returned binding names the callee's result even if the caller transforms or
discards it.
A thrown binding names the callee's exception. Both names are local to their
arm.

```c filename=outcomes_payload_bindings.c
int32 helper(int32 x) { return x; }
int32 live(void) { return helper(5) + 1; }
int32 discard(void) { helper(5); return 6; }
```

```click
verifying "outcomes_payload_bindings.c";

int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int32 live() throws int32 {
    ensures result == 6;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned(value) => {
            step();
            have value == 5 by close();
            close();
        }
        threw(error) => {
            have error == 7 by close();
            close();
        }
    }
}

int32 discard() throws int32 {
    ensures result == 6;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned(value) => {
            step();
            have value == 5 by close();
            close();
        }
        threw(error) => {
            have error == 7 by close();
            close();
        }
    }
}

```

```expect
pass
```
