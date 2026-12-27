# a call in one branch arm keeps an index in its owned range

The call in the `if` lends `*q`. After the arms join, `r[i]` is still inside
the owned range `r[0..2]`.

```c filename=a_call_in_one_branch_arm_keeps_an_index_in_its_owned_range.c
void wr(int *q);
int f(int *r, int *q, int c, int i) {
    if (c) {
        wr(q);
    }
    int z = r[i];
    return z;
}
```

```click
verifying "a_call_in_one_branch_arm_keeps_an_index_in_its_owned_range.c";

extern void wr(int32* q) { owns *q; }

int32 f(int32* r, int32* q, int32 c, int32 i) {
    owns r[0..2];
    owns *q;
    requires 0 <= i;
    requires i < 2;
    ensures result == r[i];
} by {
    branch {
        true => { step(); }
        false => { }
    }
    step_until(function.exit);
}
```

```expect
pass
```
