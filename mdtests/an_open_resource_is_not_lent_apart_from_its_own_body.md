# An open resource is not lent apart from its own body

Inside `with (one(p))` the resource is listed beside the cells it describes.
They are not two owners, so a call may not view one and own the other.

```c filename=an_open_resource_is_not_lent_apart_from_its_own_body.c
void take(int *p, int *y);
int f(int *p, int *y) { *p = 1; take(p, y); return *p; }
```

```click
verifying "an_open_resource_is_not_lent_apart_from_its_own_body.c";

resource one(p: int32*) { owns *p; }
extern void take(int32* p, int32* y) { views one(p); owns *y; }

int32 f(int32* p, int32* y) {
    requires y == p;
    owns one(p);
    ensures result == 1;
} by {
    with (one(p)) { step(); step(); step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: A required resource overlaps a live borrow.
```
