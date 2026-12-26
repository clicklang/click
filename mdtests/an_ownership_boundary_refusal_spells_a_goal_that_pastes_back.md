# An ownership-boundary refusal spells a goal that pastes back as a `have`

`f` lends `run(row, cells, n)`, whose cells end at a symbolic index, and keeps
the job, the old log and its own local. The resource also states a fact about
`row->n`, which it does not own, so that its cells are apart from the rest is
not established implicitly and the call is refused.

The refusal states the pending goal in its authored Surface form: `old(...)`
for a pointer read at entry, and a cast for the byte view of the local `log`.
Written as `have <goal> by close();` before the call, that text verifies; the
`symbolic_ownership_boundary_refusal_goal_pastes_back_as_a_have` test checks
this against the current refusal text.

```c filename=lend_folded_range.c
struct job {
    int *log;
    int done;
};

struct row {
    int n;
};

void put(struct row *row, int *cells, int n);

int f(struct job *job, struct row *row, int *cells, int n) {
    int *log = job->log;
    job->log = 0;
    put(row, cells, n);
    log[0] = n;
    return 0;
}
```

```click
resource run(row: struct row*, p: int32*, n: int32) { views row->n; fact row->n <= n; owns p[0..n + 1]; }

verifying "lend_folded_range.c";

extern void put(struct row *row, int32 *cells, int32 n) {
    requires 0 <= n and n < 100;
    views run(row, cells, n);
}

int32 f(struct job *job, struct row *row, int32 *cells, int32 n) {
    requires 0 <= n and n < 100;
    owns job->log;
    owns job->done;
    consumes job->log[0..8];
    owns run(row, cells, n);
    ensures result == 0;
} by {
    step_until(statement(2).entry);
    // The boundary between the lent range and what `f` keeps is not stated here.
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: pending goal: separate(memory((cells as (int32 *))[0..(n + 1)]), ((memory((job as (int32 **))[0..1]) * memory((job as (int32 *))[2..4])) * (memory(old((job->log as (int32 *)))[0..8]) * memory(((&log as (void *)) as (uint8 *))[0..8]))))
```
