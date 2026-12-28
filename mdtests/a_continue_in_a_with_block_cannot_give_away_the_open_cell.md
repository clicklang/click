# A continue in a with block cannot give away the open cell

One pass gives `*p` away and returns to the loop head by `continue`. The other
passes keep it, but every path back has to return the cell.

```c filename=a_continue_in_a_with_block_cannot_give_away_the_open_cell.c
void take(int *p);
int f(int *p) {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        if (i == 2) { take(p); continue; }
    }
    return 0;
}
```

```click
verifying "a_continue_in_a_with_block_cannot_give_away_the_open_cell.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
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
