# The stated guard must be the nested resource's own

`filled` states that `q` is not null, but the pointer it loads is held by
`cell(p)`, whose guard is about `p`. The parameter names must not be confused:
`cell` calls its own parameter `q`.

```c filename=guarded_holder.c
struct box { int n; int *data; };
int idle(struct box *p, struct box *q) { return 0; }
```

```click
resource cell(q: struct box*) {
    if q != 0 {
        owns *q;
    }
}

resource filled(p: struct box*, q: struct box*) {
    fact q != 0;
    owns cell(p);
    owns p->data[0..1];
}

verifying "guarded_holder.c";

int32 idle(struct box* p, struct box* q) {
    ensures result == 0;
}
```

```expect
fail: resource `filled` base reads
```
