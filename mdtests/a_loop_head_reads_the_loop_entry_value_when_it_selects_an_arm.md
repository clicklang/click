# A loop head reads the loop-entry value when it selects an arm

The invariant says that `c` holds a cell while `i` has its loop-entry value, which
is true only of the first pass. The loop head used to read `at(loop(0).entry, i)`
as its own `i` when it chose the arm of `c` whose cells the body may read. The
condition was then always true, and the load through a null `p` on the second pass
verified.

```c filename=a_loop_head_reads_the_loop_entry_value_when_it_selects_an_arm.c
void drop_cell(int32* p);

int32 f(int32* p) {
    int32 i = 0;
    int32 s = 0;
    while (i < 2) {
        s = *p;
        drop_cell(p);
        p = 0;
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "a_loop_head_reads_the_loop_entry_value_when_it_selects_an_arm.c";

spec enum Model { Empty, Value(int32) }

resource cell(p: int32*) {
    field model: Model;
    match model {
        Model::Empty => { fact p == 0; },
        Model::Value(v) => { owns p[0..1]; fact p[0] == v; },
    }
}

extern void drop_cell(int32* p) { consumes c: cell(p); }

int32 f(int32* p) {
    requires p != 0;
    consumes c: cell(p);
    requires c.model != Model::Empty;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns c: cell(p);
        decreases 2 - i;
        invariant i >= 0 and i <= 2;
        invariant i == at(loop(0).entry, i) implies c.model != Model::Empty;
        maintain by {
            step();
            step();
            step();
            let c = fold(cell(p), { model: Model::Empty });
            step();
        }
    }
}
```

```expect
fail: missing resource fact `views p[0]`
```
