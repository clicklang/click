# A block is not usable after a call returns another with its size inside

A buffer keeps its size in its own first field, which the caller cannot read once
the buffer is given up.

```c filename=t.c
struct buffer { int capacity; int used; };
struct buffer *resize(struct buffer *p);
void drop(struct buffer *p);
int f(struct buffer *p) {
    struct buffer *r = 0;
    r = resize(p);
    int u = p == 0;
    drop(r);
    return u;
}
```

```click
verifying "t.c";

spec enum Size { None, Some(int32) }

resource buffer_at(p: struct buffer*) {
    field size: Size;
    match size {
        Size::None => { fact p == 0; },
        Size::Some(n) => {
            fact 1 <= n;
            fact n <= 100;
            owns *p;
            fact p->capacity == n;
            owns allocation(p, n * 8);
            fact p != 0;
        },
    }
}

extern struct buffer* resize(struct buffer* p) {
    consumes h: buffer_at(p);
    produces k: buffer_at(result);
    ensures result != p;
}

extern void drop(struct buffer* p) { consumes h: buffer_at(p); }

int32 f(struct buffer* p) {
    consumes h: buffer_at(p);
    requires p != 0;
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    let { k: k } = step(resize, { h: h });
    step_until(statement(3).entry);
    step(drop, { h: k });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
