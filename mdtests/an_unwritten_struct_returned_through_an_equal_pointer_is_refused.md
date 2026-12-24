# An unwritten struct returned through an equal pointer is refused

The contract states `q` equal to `p`, whose storage may be unwritten.

```c filename=copy.c
struct s { char tag; int x; };
struct s f(struct s *p, struct s *q) {
    return *q;
}
```

```click
verifying "copy.c";

struct s f(struct s* p, struct s* q) {
    requires q == p;
    owns uninitialized(p[0..1]);
}
```

```expect
fail: read of uninitialized storage
```
