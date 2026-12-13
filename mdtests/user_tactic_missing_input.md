# A tactic cannot infer an input the caller does not hold

```c filename=user_tactic_missing_input.c
void caller(void) {}
```

```click
verifying "user_tactic_missing_input.c";

resource Counter() { field revision: int32; }

tactic touch() {
    owns item: Counter();
} by {
    have item.revision == item.revision;
}

void caller() {
    ensures true;
} by {
    touch();
    step_until(function.exit);
}
```

```expect
fail: cannot infer a unique owned instance for `item`
```
