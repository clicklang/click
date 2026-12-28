# A branch join under a view forgets what a call wrote

The join keeps the viewed `input` and nothing about `out[0]`, which the call on
one arm may have changed.

```c filename=a_branch_join_under_a_view_forgets_what_a_call_wrote.c
void set(int *out) { *out = 1; }
int run(int *out, const int *input, int choice) {
    if (choice) { set(out); }
    return *out;
}
```

```click
verifying "a_branch_join_under_a_view_forgets_what_a_call_wrote.c";

void set(int32 *out) {
    owns out[0..1];
} by { step(); }

int32 run(int32 *out, const int32 *input, int32 choice) {
    owns out[0..1];
    views input[0..1];
    ensures result == old(out[0]);
} by {
    branch {
        true => { step(); }
        false => {}
    }
    step();
}
```

```expect
fail: `ensures result == old(out[0])` failed
```
