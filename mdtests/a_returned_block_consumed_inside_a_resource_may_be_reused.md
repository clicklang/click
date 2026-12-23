# A returned block consumed inside a resource may be reused

The control for `a_returned_block_consumed_inside_a_resource_is_not_live.md`:
the same program, with both outcomes allowed.

```c filename=returned_blocks.c
int *mk(int n);
void eat(int *p);

int f(void) {
    int *a = mk(4);
    unsigned long k = (unsigned long)a;
    eat(a);
    int *b = mk(4);
    int same = k == (unsigned long)b;
    eat(b);
    return same;
}
```

```click
verifying "returned_blocks.c";

extern int32* mk(int32 n) {
    requires n >= 0;
    allocates(result, n);
}

resource inner(p: int32*) { owns allocation(p, 4); }

resource outer(p: int32*) { owns inner(p); }

extern void eat(int32* p) { consumes outer(p); }

int32 f() {
    ensures result == 0 or result == 1;
} by {
    step_until(statement(2).entry);
    fold(inner(a));
    fold(outer(a));
    step();
    step_until(statement(5).entry);
    fold(inner(b));
    fold(outer(b));
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
