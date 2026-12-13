# A nonempty tactic map must supply every input

```c filename=user_tactic_partial_input_map.c
void caller(void) {}
```

```click
verifying "user_tactic_partial_input_map.c";

resource Counter() { field revision: int32; }
resource Extra() { field tag: int32; }

tactic touch() {
    owns item: Counter();
    owns second: Extra();
} by {
    have item.revision == item.revision;
}

void caller() {
    owns local: Counter();
    owns extra: Extra();
} by {
    touch({ item: local });
    step_until(function.exit);
}
```

```expect
fail: call map omits `touch` binder `second`
```
