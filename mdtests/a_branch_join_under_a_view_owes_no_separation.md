# A branch join under a view owes no separation

A branch join keeps what both arms agree on and forgets the cells they
disagree about. While a view is active, each arm's stores were already
checked against the borrowed memory when they ran, so the join itself owes
nothing: here both arms write the owned `out[0]` beside the viewed `input`,
and the joined proof continues without restating that separation.

```c filename=a_branch_join_under_a_view_owes_no_separation.c
int run(int *out, const int *input, int choice) {
    if (choice) {
        *out = 10;
    } else {
        *out = 11;
    }
    return *input;
}
```

```click
verifying "a_branch_join_under_a_view_owes_no_separation.c";
int32 run(int32 *out, const int32 *input, int32 choice) {
    owns out[0..2];
    views input[0..1];
    ensures result == old(input[0]);
} by {
    branch {
        true => { step(); }
        false => { step(); }
    }
    step();
}
```

```expect
pass
```
