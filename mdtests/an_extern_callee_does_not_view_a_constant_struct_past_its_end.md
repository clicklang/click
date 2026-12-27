# An extern callee does not view a constant struct past its end

`peek` may read a second struct behind `both`.

```c filename=an_extern_callee_does_not_view_a_constant_struct_past_its_end.c
struct pair { int a; int b; };
const struct pair both = {1, 2};
int peek(const struct pair *p);
int run(void) { return peek(&both); }
```

```click
verifying "an_extern_callee_does_not_view_a_constant_struct_past_its_end.c";

extern int32 peek(const struct pair* p) { views p[0..2]; }
int32 run() { ensures result == result; }
```

```expect
fail: missing resource fact `views
```
