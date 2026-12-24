# A named contract supplies the members its implementation's clauses name

`h` needs `q->a` inside the object `q` designates. `K` says nothing about `q`, so
`h` does not satisfy it, though the range `h` views is empty.

```c filename=run.c
struct S { int b; int a[4]; };
int h(struct S *q, int *z) { int *t = &q->a[0]; return 0; }
int use(int (*f)(struct S *, int *), struct S *q, int *z) { return f(q, z); }
int top(struct S *q, int *z) { return use(&h, q, z); }
```

```click
verifying "run.c";

contract int32 K(struct S* q, int32* z) { owns z[0..1]; ensures result == 0; }

int32 h(struct S* q, int32* z) { views q->a[0..0]; views z[0..1]; ensures result == 0; }

int32 use(int32 (*f)(struct S*, int32*), struct S* q, int32* z) {
    requires K(f);
    owns z[0..1];
    ensures result == 0;
}

int32 top(struct S* q, int32* z) { owns z[0..1]; ensures result == 0; }
```

```expect
fail: function `h` does not satisfy named contract `K`
```
