# A branch join under a view accepts different writes in its arms

The arms leave different histories: two calls against one, a call against a
store, and a join inside one arm. A value read before the branch stays known
after it.

```c filename=a_branch_join_under_a_view_accepts_different_writes.c
void set(int *out) { *out = 1; }
void other(int *out) { *out = 2; }
int calls(int *out, const int *input, int choice) {
    if (choice) { set(out); set(out); } else { other(out); }
    return *input;
}
int stores(int *out, const int *input, int choice) {
    int before = *input;
    if (choice) { set(out); } else { *out = 3; }
    return *input;
}
int nested(int *out, const int *input, int a, int b) {
    if (a) { if (b) { *out = 1; } }
    return *input;
}
```

```click
verifying "a_branch_join_under_a_view_accepts_different_writes.c";

void set(int32 *out) {
    owns out[0..1];
} by { step(); }

void other(int32 *out) {
    owns out[0..1];
} by { step(); }

int32 calls(int32 *out, const int32 *input, int32 choice) {
    owns out[0..1];
    views input[0..1];
    ensures result == old(input[0]);
} by {
    branch {
        true => { step(); step(); }
        false => { step(); }
    }
    step();
}

int32 stores(int32 *out, const int32 *input, int32 choice) {
    owns out[0..1];
    views input[0..1];
    ensures result == old(input[0]);
} by {
    step();
    step();
    branch {
        true => { step(); }
        false => { step(); }
    }
    step();
}

int32 nested(int32 *out, const int32 *input, int32 a, int32 b) {
    owns out[0..1];
    views input[0..1];
    ensures result == old(input[0]);
} by {
    branch {
        true => {
            branch {
                true => { step(); }
                false => {}
            }
        }
        false => {}
    }
    step();
}
```

```expect
pass
```
