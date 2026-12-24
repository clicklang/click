# Resolve the operand of `exact` inside a cast

Click reads `1.0` as a tuple projection. Resolve it inside `exact` before
lowering the masked pointer cast, so the invalid projection is a type error.

```c filename=e.c
struct rb_node { unsigned long w; struct rb_node *l; struct rb_node *r; };
int f(struct rb_node *n, struct rb_node *p) { return 0; }
```

```click
verifying "e.c";
int32 f(struct rb_node *n, struct rb_node *p) {
    owns *n;
    requires ((n->w & 18446744073709551612u64) as (struct rb_node *)) == p;
    ensures result == 0 by {
        have ((exact(1.0) & 18446744073709551612u64) as Pointer) == p by { close(); }
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: `&` requires integer operands: `exact` takes a memory read: `1.0`
```
