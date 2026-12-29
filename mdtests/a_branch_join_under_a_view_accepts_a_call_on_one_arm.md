# A branch join under a view accepts a call on one arm

Only one arm calls `set`, which writes the owned `out[0]` beside the viewed
`input`. The call leaves a marker in that arm's memory history and records the
byte it initialized. Neither is storage, so the arms still agree on their
allocations and blocks, and the join keeps the view.

```c filename=a_branch_join_under_a_view_accepts_a_call_on_one_arm.c
void set(int *out) { *out = 1; }
int run(int *out, const int *input, int choice) {
    if (choice) { set(out); }
    return *input;
}
```

```click
verifying "a_branch_join_under_a_view_accepts_a_call_on_one_arm.c";

void set(int32 *out) {
    owns out[0..1];
} by { step(); }

int32 run(int32 *out, const int32 *input, int32 choice) {
    owns out[0..1];
    views input[0..1];
    ensures result == old(input[0]);
} by {
    branch {
        true => { step(); }
        false => {}
    }
    step();
}
```

```expect
pass
```
