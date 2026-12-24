# nested composite observation is not automatic

This records the bounded-automation boundary for composite resources. Direct
hidden contained owned-memory resources expose folded-resource
`separate(...)` facts, but the implicit tail does not recursively observe nested composite
resources. The corresponding positive example uses an explicit chain of
`observe(...)` steps.

```c filename=observe_nested_owner_buffer.c
struct owner {
    int32 len;
    int32 cap;
    int32* data;
};

int32 observe_nested_owner_buffer(struct owner* owner) {
    return 0;
}
```

```click
resource backing_buffer(data: int32*, cap: int32) {
    owns data[0..cap];
}

resource nested_owned_buffer(owner: struct owner*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns backing_buffer(owner->data, owner->cap);
    fact 0 <= owner->len;
    fact owner->len <= owner->cap;
}

verifying "observe_nested_owner_buffer.c";

int32 observe_nested_owner_buffer(struct owner* owner) {
    consumes nested_owned_buffer(owner);

    ensures separate(memory(*owner), memory(owner->data[0..owner->cap]));
}
```

```expect
fail: separate
```
