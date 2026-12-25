# `defined` of a converted address claims the address

A conversion between pointer types adds no operation, so `defined` of the
converted sum or member address says what it says of the address itself.

```c filename=run.c
struct S { int b; int c; };
int g(char *p, long k) { return 0; }
int f(char *p, long k) { return g(p, k); }
int h(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(char* p, int64 k) {
    requires defined((p + k) as (int32 *));
    ensures defined(p + k);
}

int32 f(char* p, int64 k) {
    requires defined(p + k);
    ensures defined((p + k) as (int32 *));
}

int32 h(struct S* q) {
    requires defined((&q->c) as (uint8 *));
    ensures defined(&q->c);
}
```

```expect
pass
```
