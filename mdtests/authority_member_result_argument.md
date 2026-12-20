# A produced member can combine entry arguments with the returned value

```c filename=issue.c
int32 issue(int32* pool, int32 n) { return 7; }
void run() {
    int32 pool = 0;
    int32 x = issue(&pool, 3);
}
```

```click
authorized resource ticket(pool: int32*, start: int32, end: int32) {}
verifying "issue.c";
int32 issue(int32* pool, int32 n) {
    owns authority(ticket(pool, _, _));
    requires defined(count(ticket(pool, _, _)) + 1);
    produces ticket(pool, old(n), result);
    ensures result == 7;
} by {
    create(ticket(pool, n, 7));
    step_until(function.exit);
}
void run() { ensures 1 == 1; } by {
    step(); step();
    create(authority(ticket(&pool, _, _)));
    step(); step(); step();
    have count(ticket(&pool, _, _)) == 1;
    destroy(ticket(&pool, 3, x));
    destroy(authority(ticket(&pool, _, _)));
}
```

```expect
pass
```
