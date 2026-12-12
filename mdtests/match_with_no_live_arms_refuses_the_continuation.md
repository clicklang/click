# Returning constructor arms leave no continuation
```c filename=read.c
int read(int *p) { return *p; }
```

```click
verifying "read.c";
spec enum Choice { Left, Right }
resource cell(p: int32*) { field tag: Choice; owns p[0..1]; }

int read(int32* p) {
    owns c: cell(p);
    ensures result == p[0];
} by {
    match c.tag {
        Choice::Left => { step_until(function.exit); },
        Choice::Right => { step_until(function.exit); },
    }
    have result == p[0];
    close();
}
```

```expect
fail: no `match` arm reaches the continuation
```
