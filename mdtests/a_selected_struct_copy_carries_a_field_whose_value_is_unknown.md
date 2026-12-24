# A selected struct copy carries a field whose value is unknown

The call leaves `a.b` with a value the caller does not know. The copy writes that
unknown value into `d.b`. It used to skip the field, which left `d.b` reading as
the `false` it held before the copy; `f(1)` returns 1.

```c filename=copy.c
#include <stdbool.h>
struct s { bool b; int x; };
void set(struct s *p) { p->b = true; }
int f(int c) {
    struct s a; struct s b; struct s d;
    a.b = false; a.x = 1; b.b = false; b.x = 1; d.b = false; d.x = 2;
    set(&a);
    d = c ? a : b;
    if (d.b) { return 1; }
    return 0;
}
```

```click
verifying "copy.c";

void set(struct s* p) {
    owns p->b;
}

int32 f(int32 c) {
    requires c != 0;
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed
```
