# A tactic can infer a uniquely held input under another name

```c filename=user_tactic_infers_inputs.c
void caller(void) {}
```

```click
verifying "user_tactic_infers_inputs.c";

resource Counter() { field revision: int32; }

tactic touch() {
    owns item: Counter();
    requires item.revision == 7;
    ensures item.revision == 7;
} by {
    have item.revision == 7;
}

void caller() {
    owns local: Counter();
    requires local.revision == 7;
    ensures local.revision == 7;
} by {
    touch();
    touch({});
    step_until(function.exit);
}
```

```expect
pass
```
