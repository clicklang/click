# A guarded nested resource holds a pointer when its owner states the guard

`cell(q)` owns `*q` only when `q` is not null. A body that states `q != 0`, as
a fact or as its own guard, therefore owns `q->data` through it, and may own
the memory that pointer names.

```c filename=guarded_holder.c
struct box { int n; int *data; };
int set(struct box *q) { q->data[0] = 7; return q->data[0]; }
int set_unless_null(struct box *q) {
    if (q == 0) return 7;
    q->data[0] = 7;
    return q->data[0];
}
```

```click
resource cell(q: struct box*) {
    if q != 0 {
        owns *q;
    }
}

resource filled(q: struct box*) {
    fact q != 0;
    owns cell(q);
    owns q->data[0..1];
}

resource maybe_filled(q: struct box*) {
    if q != 0 {
        owns cell(q);
        owns q->data[0..1];
    }
}

verifying "guarded_holder.c";

int32 set(struct box* q) {
    owns filled(q);
    ensures result == 7;
} by {
    unfold(filled(q));
    unfold(cell(q));
    step();
    step();
    fold(cell(q));
    fold(filled(q));
    close();
}

int32 set_unless_null(struct box* q) {
    owns maybe_filled(q);
    ensures result == 7;
} by {
    if q == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(maybe_filled(q));
        unfold(cell(q));
        step_until(function.exit);
        fold(cell(q));
        fold(maybe_filled(q));
        close();
    }
}
```

```expect
pass
```
