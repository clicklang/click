# A loop-entry condition selects an arm at every head

The accepted counterpart of
`a_loop_head_reads_the_loop_entry_value_when_it_selects_an_arm.md`. The condition reads
`i` at the loop entry, where it is 0 for every pass, so the invariant selects the
arm that lets every pass read `*p`.

```c filename=a_loop_entry_condition_selects_an_arm_at_every_head.c
void drop_cell(int32* p);

int32 f(int32* p) {
    int32 i = 0;
    int32 s = 0;
    while (i < 2) {
        s = *p;
        i = i + 1;
    }
    drop_cell(p);
    return 0;
}
```

```click
verifying "a_loop_entry_condition_selects_an_arm_at_every_head.c";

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
        invariant at(loop(0).entry, i) == 0;
        invariant at(loop(0).entry, i) == 0 implies c.model != Model::Empty;
    }
}
```

```expect
pass
```
