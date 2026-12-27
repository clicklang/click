# A loop in a proof if cannot give away the cell of an open resource

The loop of `a_loop_in_a_branch_arm_cannot_give_away_the_cell_of_an_open_resource.md`,
reached through the arms of a proof `if` inside the scope.

```c filename=a_loop_in_a_proof_if_cannot_give_away_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
int f(int *p, int n) { int i = 0; while (i < 3) { i = i + 1; take(p); } return 0; }
```

```click
verifying "a_loop_in_a_proof_if_cannot_give_away_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p, int32 n) { owns cell(p); ensures 0 == 0; } by {
    step(); step();
    with (cell(p)) {
        if (n == 0) { loop { decreases 3 - i; invariant i <= 3; } } else { loop { decreases 3 - i; invariant i <= 3; } }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
