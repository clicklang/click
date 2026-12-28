# An open resource is not opened under an equal pointer

The scopes name the one held box through `*h` and through `p`. The second
would expose its cells again beside the first.

```c filename=an_open_resource_is_not_opened_under_an_equal_pointer.c
struct s { int *d; int n; };
void f(struct s **h, struct s *p) { }
```

```click
verifying "an_open_resource_is_not_opened_under_an_equal_pointer.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
void f(struct s** h, struct s* p) {
    owns *h;
    owns buf(*h);
    requires *h == p;
} by { with (buf(p)) { with (buf(*h)) { } } step_until(function.exit); close(); }
```

```expect
fail: population body is already open
```
