# A loop pass may lend the cell of an open resource

Each pass gives `*p` away and takes it back before it returns to the loop head,
so the head holds the cell beside the open `cell(p)` on every visit, and the
scope closes after the loop.

```c filename=a_loop_pass_may_lend_the_cell_of_an_open_resource.c
void take(int *p);
void give(int *p);
int f(int *p) { int i = 0; while (i < 3) { i = i + 1; take(p); give(p); } *p = 5; return 0; }
```

```click
verifying "a_loop_pass_may_lend_the_cell_of_an_open_resource.c";
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
int32 f(int32* p) { owns cell(p); ensures p[0] == 5; } by {
    step(); step();
    with (cell(p)) { loop { decreases 3 - i; invariant i <= 3; } step(); have p[0] == 5 by close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
