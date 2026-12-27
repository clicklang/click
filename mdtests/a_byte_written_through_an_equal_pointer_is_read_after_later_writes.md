# A byte written through an equal pointer is read after later writes

The clause names the unwritten storage from `p` and the program uses `q`. The
write `q->b = 5` is on record under `q`, so the read of `q->b` owes nothing,
although no write is on record under `p`.

```c filename=t.c
struct s { unsigned char a; unsigned char b; int c; };
int f(struct s *p, struct s *q) {
    q->b = 5;
    q->a = 1;
    q->c = 2;
    return q->b;
}
```

```click
verifying "t.c";

int32 f(struct s* p, struct s* q) {
    requires p == q;
    owns uninitialized(p[0..1]);
    ensures result == 5;
}
```

```expect
pass
```
