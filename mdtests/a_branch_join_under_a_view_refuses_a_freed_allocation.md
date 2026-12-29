# A branch join under a view refuses a freed allocation

One arm frees `p` and the other keeps it, so the arms disagree on what is
allocated while `input` is viewed. The join is refused, unlike one whose arms
differ only in the bytes they wrote
([`a_branch_join_under_a_view_accepts_a_call_on_one_arm.md`](a_branch_join_under_a_view_accepts_a_call_on_one_arm.md)).

```c filename=a_branch_join_under_a_view_refuses_a_freed_allocation.c
void drop(int *p) { free(p); }
int run(int *p, const int *input, int error) {
    if (error) { drop(p); }
    return *input;
}
```

```click
resource maybe(p: int32*, error: int32) {
    if error == 0 { owns allocation(p, 4); owns p[0..1]; }
}
verifying "a_branch_join_under_a_view_refuses_a_freed_allocation.c";
void drop(int32 *p) { consumes allocation(p, 4); consumes p[0..1]; } by { step(); }
int32 run(int32 *p, const int32 *input, int32 error) {
    consumes allocation(p, 4);
    consumes p[0..1];
    views input[0..1];
    produces maybe(p, error);
    ensures result == old(input[0]);
} by {
    branch ensuring { owns maybe(p, error); } {
        true => { step(); fold(maybe(p, error)); }
        false => { fold(maybe(p, error)); }
    }
    step();
}
```

```expect
fail: unsupported allocation or block delta
```
