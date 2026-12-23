# An index whose byte distance fits is inside the range

The accepted side of
[the wrapped byte distance](an_index_whose_byte_distance_wraps_is_outside_the_range.md):
a constant index, a bounded symbolic one, and an element of a member array.

```c filename=t.c
struct s {
    long a[4];
    long b;
};

void constant(long *p, int i) {
    p[i] = 2;
}

void bounded(long *p, int i, int n) {
    p[i] = 2;
}

void member(struct s *s, int i) {
    long *q = s->a;
    q[i] = 2;
}
```

```click
verifying "t.c";
void constant(int64 *p, int32 i) {
    owns p[0..4];
    requires i == 3;
    ensures true;
}

void bounded(int64 *p, int32 i, int32 n) {
    owns p[0..n];
    requires 0 <= i;
    requires i < n;
    ensures true;
}

void member(struct s *s, int32 i) {
    owns *s;
    requires 0 <= i;
    requires i < 4;
    ensures true;
}
```

```expect
pass
```
