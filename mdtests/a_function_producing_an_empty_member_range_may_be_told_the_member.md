# A producer of an empty member range can require the member

`requires defined(&q->a[0])` or memory held there supplies what
`produces q->a[0..0]` claims.

```c filename=run.c
struct S { int b; int a[4]; };
int g(struct S *q) { return 0; }
int h(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(struct S* q) {
    requires defined(&q->a);
    produces q->a[0..0];
}

int32 h(struct S* q) {
    views q[0..1];
    produces q->a[0..0];
}
```

```expect
pass
```
