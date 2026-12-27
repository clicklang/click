# A loop pass cannot give away the cell of an open resource

Every pass gives `*p` to `take`, so the second pass, and the code after the
loop, no longer own it. `cell(p)` is open and stays listed beside its body, but
it does not stand in for the missing cell when the pass returns to the loop
head. The accepted companion is
`a_loop_pass_may_lend_the_cell_of_an_open_resource.md`.

```c filename=a_loop_pass_cannot_give_away_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
int f(int *p) { int i = 0; while (i < 3) { i = i + 1; take(p); } return 0; }
```

```click
verifying "a_loop_pass_cannot_give_away_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p) { owns cell(p); ensures 0 == 0; } by {
    step(); step();
    with (cell(p)) { loop { decreases 3 - i; invariant i <= 3; } }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
