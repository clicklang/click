# An inner loop cannot give away the cell of an open resource

The outer loop's `maintain` block opens `cell(p)` around an inner loop whose
every pass gives `*p` away.

```c filename=an_inner_loop_cannot_give_away_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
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
verifying "an_inner_loop_cannot_give_away_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p) { owns cell(p); ensures 0 == 0; } by {
    step(); step(); step(); step();
    loop {
        decreases 1 - j;
        invariant j <= 1;
        maintain by {
            step(); step();
            with (cell(p)) { loop { decreases 3 - i; invariant i <= 3; } }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
