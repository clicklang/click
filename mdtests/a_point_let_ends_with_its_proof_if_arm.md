# A point `let` ends with its proof `if` arm

A point name is scoped like any proof binder: one bound inside an arm of a
proof `if` is gone after the arms rejoin, and naming it is refused.

```c filename=a_point_let_ends_with_its_proof_if_arm.c
int32 bump(int32* p) {
    p[0] = p[0] + 1;
    return 0;
}
```

```click
verifying "a_point_let_ends_with_its_proof_if_arm.c";

int32 bump(int32* p) {
    owns p[0..1];
    requires p[0] < 2147483647;
    ensures p[0] == old(p[0]) + 1;
} by {
    if p[0] > 0 ensuring {} then {
        let before_write = statement(0).entry;
    } else {
    }
    step();
    have p[0] == at(before_write, p[0]) + 1;
}
```

```expect
fail: its `let before_write = ...;` block has ended; no point names are in scope here
```
