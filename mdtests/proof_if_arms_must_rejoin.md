# A bare proof `if` cannot have a shared continuation

The `then` arm unfolds the slot and the `else` arm leaves it folded. A bare
proof `if` finishes in each arm, so Click refuses the tactics written after
the split. A proof that needs a shared continuation declares what the arms
establish with `ensuring`.

```c filename=proof_if_arms_must_rejoin.c
struct cell { int32 value; };

int32 peek(struct cell *node, int32 x) {
    int32 a;
    a = 0;
    return a;
}
```

```click
verifying "proof_if_arms_must_rejoin.c";

resource slot(p: struct cell*) {
    field model: int32;
    owns p->value;
    fact p->value == model;
}

int32 peek(struct cell* node, int32 x) {
    requires node != 0;
    owns c: slot(node);
    ensures result == 0;
} by {
    step();
    if x <= 0 {
        unfold(c);
    } else {
        have x > 0;
    }
    step();
    step();
    close();
}
```

```expect
fail: a proof `if` without `ensuring` finishes its proof in each arm
```
