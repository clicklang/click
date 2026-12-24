# A nested array's row index must be in bounds

`s->a[2][1]` is past the last row of `int a[2][2]`, even though the struct is
owned.

```c filename=nested.c
struct grid { int a[2][2]; int t; };

int f(struct grid *s) {
    int *p = &s->a[2][1];
    return 0;
}
```

```click
verifying "nested.c";

int32 f(struct grid* s) {
    owns *s;
    ensures 0 == 0;
}
```

```expect
fail: array subobject index must be at least 0 and less than 2
```
