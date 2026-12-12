# A void call has no returned value to bind

```c filename=outcomes_rejects_named_void_return.c
void helper(void) {}
int32 caller(void) { helper(); return 6; }
```

```click
verifying "outcomes_rejects_named_void_return.c";

void helper() throws int32 {
    exceptional ensures exception == 7;
}

int32 caller() throws int32 {
    ensures result == 6;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned(value) => {
            step();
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
fail: this call edge has no bindable payload
```
