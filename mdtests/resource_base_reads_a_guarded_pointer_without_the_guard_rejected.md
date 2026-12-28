# A guarded nested resource may hold nothing

`cell(p)` owns `*p` only when `p` is not null, and `filled` does not say that it
is. The pointer `p->data` may then belong to someone else.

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
