# Only the execution step inside a resource scope requires a live frontier

```c filename=with_step_after_return.c
int32 read(int32* p) { return 0; }
```

```click
verifying "with_step_after_return.c";

resource cell(p: int32*) { views *p; }

int32 read(int32* p) {
    views cell(p);
    ensures result == 0;
} by {
    step_until(function.exit);
    with(cell(p)) {
        step();
    }
}
```

```expect
fail: `step()` cannot run after execution already reached function exit
```
