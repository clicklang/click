# A store to one union member forgets the others

`b[0]` shares its byte with `n`, so `n` need not keep its value.

```c filename=tagged.c
union value { int n; unsigned char b[4]; };
struct tagged { int tag; union value u; int t; };

int f(struct tagged *s) {
    s->u.b[0] = 7;
    return 0;
}
```

```click
verifying "tagged.c";

int32 f(struct tagged* s) {
    owns *s;
    ensures s->u.n == old(s->u.n);
}
```

```expect
fail: s->u.n == old(s->u.n)
```
