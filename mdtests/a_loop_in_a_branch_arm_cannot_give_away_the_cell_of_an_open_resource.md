# A loop in a branch arm cannot give away the cell of an open resource

Every pass gives `*p` to `take`, so the next pass, and the code after the loop,
no longer own it. `cell(p)` is open and stays listed beside its body, but it does
not stand in for the missing cell when the pass returns to the loop head. The
accepted companion is
`a_loop_in_a_branch_arm_may_lend_the_cell_of_an_open_resource.md`.

```c filename=a_loop_in_a_branch_arm_cannot_give_away_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
int f(int *p, int c) { int i = 0; if (c == 1) { while (i < 3) { i = i + 1; take(p); } } return 0; }
```

```click
verifying "a_loop_in_a_branch_arm_cannot_give_away_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p, int32 c) { owns cell(p); ensures 0 == 0; } by {
    step(); step();
    with (cell(p)) {
        branch { true => { loop { decreases 3 - i; invariant i <= 3; } } false => { } }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
