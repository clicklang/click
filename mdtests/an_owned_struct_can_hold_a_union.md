# An owned struct can hold a union

`owns *s` and `views *s` cover a union field. A read chooses the member, and a
store to one member leaves the struct's other fields as they were.

```c filename=tagged.c
union value { int n; unsigned char b[4]; };
struct tagged { int tag; union value u; int t; };

int other_field(struct tagged *s) {
    s->u.b[0] = 7;
    return s->t;
}

int member(struct tagged *s) {
    return s->u.n;
}

int element(struct tagged *s) {
    return s[1].u.n;
}
```

```click
verifying "tagged.c";

int32 other_field(struct tagged* s) {
    owns *s;
    ensures result == old(s->t);
}

int32 member(struct tagged* s) {
    views *s;
    ensures result == s->u.n;
}

int32 element(struct tagged* s) {
    owns s[0..2];
    ensures result == old(s[1].u.n);
}
```

```expect
pass
```
