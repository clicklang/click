# A pure function's value cannot stay fixed while a population grows

`create` raises the count by one. If `total(pool)` could read it, `total(pool)`
would be the same term before and after, and the two reveals would prove
`0 == 1`.

```c filename=issue.c
void issue(int *pool) { }
```

```click
verifying "issue.c";

authorized resource slot(pool: int32*) {}

function total(pool: int32*) -> int32 { count(slot(pool)) }

void issue(int32* pool) {
    owns authority(slot(pool));
    requires defined(count(slot(pool)) + 1);
    produces slot(pool);
    ensures 0 == 1;
} by {
    step_until(function.exit);
    have total(pool) == count(slot(pool)) by { reveal(total(pool)); close(); }
    create(slot(pool));
    have total(pool) == count(slot(pool)) by { reveal(total(pool)); close(); }
    have count(slot(pool)) == old(count(slot(pool))) + 1 by { close(); }
    have total(pool) == old(count(slot(pool))) by { close(); }
    have old(count(slot(pool))) == old(count(slot(pool))) + 1 by {
        rewrite(old(count(slot(pool))) + 1, count(slot(pool)));
        rewrite(count(slot(pool)), total(pool));
        close();
    }
    have 0 == 1 by { deduce(old(count(slot(pool))) == old(count(slot(pool))) + 1); }
    close();
}
```

```expect
fail: function `total` cannot read a resource count. Pass `count(...)` as an explicit `int32` argument at the call site
```
