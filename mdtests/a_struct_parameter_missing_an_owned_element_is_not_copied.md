# A struct parameter missing an owned element is not copied

`f` may only read `p->a[3]`, so it may not assign the whole struct.

```c filename=pieces.c
struct array { int a[5]; int b; };
void f(struct array *p, struct array *z) {
    *p = *z;
}
```

```click
verifying "pieces.c";

void f(struct array* p, struct array* z) {
    owns p->a[0..3];
    views p->a[3..4];
    owns p->a[4..5];
    owns p->b;
    views *z;
}
```

```expect
fail: missing resource fact `owns p->a[3]`
```
