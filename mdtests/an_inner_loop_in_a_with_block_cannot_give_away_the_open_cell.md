# An inner loop in a with block cannot give away the open cell

Both loops are inside the scope. The inner one gives `*p` away on every pass.

```c filename=an_inner_loop_in_a_with_block_cannot_give_away_the_open_cell.c
void take(int *p);
int f(int *p) {
    int j = 0;
    int i = 0;
    while (j < 1) {
        j = j + 1;
        i = 0;
        while (i < 3) { i = i + 1; take(p); }
    }
    return 0;
}
```

```click
verifying "an_inner_loop_in_a_with_block_cannot_give_away_the_open_cell.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
int32 f(int32* p) { owns cell(p); ensures 0 == 0; } by {
    step(); step(); step(); step();
    with (cell(p)) {
        loop {
            decreases 1 - j;
            invariant j <= 1;
            maintain by { step(); step(); loop { decreases 3 - i; invariant i <= 3; } }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
