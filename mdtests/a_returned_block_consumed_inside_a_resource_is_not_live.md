# A returned block consumed inside a resource is not live

`eat` takes the block's allocation two resources deep and may free it. The next
block may be placed at the same address, so `k` may not be compared with its
address.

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
    ensures result == 0;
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
fail: a pointer comparison requires both pointers to be live, or one to be null
```
