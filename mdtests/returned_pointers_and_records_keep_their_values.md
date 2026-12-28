# Returned pointers to live objects and returned records keep their values

Only the address of the function's own local is unknown after a `return`. A
static object outlives the call, `same` returns its caller's pointer, and
`by_value` returns the record's contents, not the address it reads them at.

```c filename=t.c
struct r { int a; };

int *lasting(void) {
    static int x;
    return &x;
}

static int *same(int *p) { return p; }

struct r by_value(void) {
    struct r v;
    struct r *p;
    v.a = 5;
    p = &v;
    return *p;
}

int f(void) {
    int x = 2;
    int *q = lasting();
    int *p = same(&x);
    struct r v = by_value();
    if (q == 0) return 0;
    return *p + v.a;
}
```

```click
verifying "t.c";

int32* lasting() { ensures result != 0; }

struct r by_value() { ensures result.a == 5; }

int32 f() { ensures result == 7; }
```

```expect
pass
```
