# A point `let` cannot take a C variable's name

A point name may not spell a C parameter or object, matching the rule for
proof binders.

```c filename=a_point_let_cannot_take_a_c_variable_name.c
int32 bump(int32* p) {
    p[0] = p[0] + 1;
    return 0;
}
```

```click
verifying "a_point_let_cannot_take_a_c_variable_name.c";

int32 bump(int32* p) {
    owns p[0..1];
    requires p[0] < 2147483647;
    ensures p[0] == old(p[0]) + 1;
} by {
    let p = statement(0).entry;
    step();
}
```

```expect
fail: `p` names a C variable here; choose another name for the point
```
