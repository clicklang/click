# `&(q + 3)->c` is the address of `c`

The member's offset was dropped from the address of a member selected through a
parenthesised sum, so the addresses of two different members compared equal.

```c filename=run.c
struct S { int b; int c; };
int g(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(struct S* q) { ensures &(q + 3)->c == &(q + 3)->b; }
```

```expect
fail: (q + 3)->c
```
