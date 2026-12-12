# A point `let` names a program point for `at`

`let name = <point>;` names a program point. Each later `at(name, ...)`
reads that point, exactly as if the point were written there.

```c filename=a_point_let_names_a_program_point_for_at.c
int32 bump(int32* p) {
    p[0] = p[0] + 1;
    p[0] = p[0] + 1;
    return 0;
}
```

```click
verifying "a_point_let_names_a_program_point_for_at.c";

int32 bump(int32* p) {
    owns p[0..1];
    requires p[0] < 2147483646;
    ensures p[0] == old(p[0]) + 2;
} by {
    let before_writes = statement(0).entry;
    let between = statement(1).entry;
    step();
    have p[0] == at(before_writes, p[0]) + 1;
    step();
    have p[0] == at(between, p[0]) + 1;
    have at(between, p[0]) == at(statement(0).entry, p[0]) + 1;
}
```

```expect
pass
```
