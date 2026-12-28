# A loop in a branch arm may lend the cell of an open resource

Each pass gives `*p` away and takes it back before it returns to the loop head,
so every visit holds the cell beside the open `cell(p)`.

```c filename=a_loop_in_a_branch_arm_may_lend_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
int f(int *p, int c) {
    int i = 0;
    if (c == 1) { while (i < 3) { i = i + 1; take(p); give(p); } }
    *p = 5;
    return 0;
}
```

```click
verifying "a_loop_in_a_branch_arm_may_lend_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p, int32 c) { owns cell(p); ensures p[0] == 5; } by {
    step(); step();
    with (cell(p)) {
        branch { true => { loop { decreases 3 - i; invariant i <= 3; } } false => { } }
        step();
        have p[0] == 5 by close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
