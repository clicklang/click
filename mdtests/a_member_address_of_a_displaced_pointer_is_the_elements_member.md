# `&(q + 3)->c` is the address of `q[3].c`

A member selected through a parenthesised sum or difference has the same address
as the member of the element the sum designates.

```c filename=run.c
struct S { int b; int c; };
int g(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(struct S* q) {
    ensures &(q + 3)->c == &q[3].c;
    ensures &(q - 1)->c == &q[-1].c;
}
```

```expect
pass
```
