# Matching the binder name does not disambiguate two held instances

```c filename=user_tactic_ambiguous_input.c
void caller(void) {}
```

```click
verifying "user_tactic_ambiguous_input.c";

resource Counter() { field revision: int32; }

tactic touch() {
    owns item: Counter();
} by {
    have item.revision == item.revision;
}

void caller() {
    owns item: Counter();
    owns other: Counter();
} by {
    touch();
    step_until(function.exit);
}
```

```expect
fail: cannot infer a unique owned instance for `item`
```
