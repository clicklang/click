# A resource field names a pointer another resource owns

`slice(s)` owns part of a buffer whose `data` pointer belongs to someone else, so
its body may not load `s->buf->data`. The field `data` holds the pointer the
resource was folded with, and the contract states that `s->buf->data` still
equals it.

```c filename=slice_first.c
struct buf { int *data; int count; };
struct slice { struct buf *buf; int start; int end; };
int first(struct slice *s) { return s->buf->data[s->start]; }
```

```click
resource slice(s: struct slice*) {
    field data: int32*;
    owns *s;
    owns data[s->start..s->end];
    fact 0 <= s->start;
    fact s->start < s->end;
}

verifying "slice_first.c";

int32 first(struct slice* s) {
    owns r: slice(s);
    views s->buf->data;
    requires r.data == s->buf->data;
    ensures r.data == old(r.data);
} by {
    let { data: d } = unfold(r);
    have s->buf->data == d;
    step();
    let r = fold(slice(s), { data: d });
    close();
}
```

```expect
pass
```
