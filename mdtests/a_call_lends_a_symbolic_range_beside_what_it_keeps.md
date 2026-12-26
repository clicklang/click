# A call lends a symbolic range beside what the caller keeps

`f` lends `run(cells, n)`, whose cells end at a symbolic index, and keeps the
job, the old log and its own local. `run(cells, n)` is one of the resources
`f` holds, and its cells are named by nothing but its arguments, so they are
separate from the others without a statement.

```c filename=lend_folded_range.c
struct job {
    int *log;
    int done;
};

void put(int *cells, int n);

int f(struct job *job, int *cells, int n) {
    int *log = job->log;
    job->log = 0;
    put(cells, n);
    log[0] = n;
    return 0;
}
```

```click
resource run(p: int32*, n: int32) { owns p[0..n + 1]; }

verifying "lend_folded_range.c";

extern void put(int32 *cells, int32 n) {
    requires 0 <= n and n < 100;
    views run(cells, n);
}

int32 f(struct job *job, int32 *cells, int32 n) {
    requires 0 <= n and n < 100;
    owns job->log;
    owns job->done;
    consumes job->log[0..8];
    owns run(cells, n);
    ensures result == 0;
} by {
    step_until(statement(2).entry);
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
