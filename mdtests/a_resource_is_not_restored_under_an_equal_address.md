# A resource is not restored under an equal address

`address(*h) == address(p)` equates only the two addresses. `p` may designate
another object, so nothing shows that `p->d` is inside it, and the fold may
not name the body through `p`. The accepted companion is
`a_resource_is_restored_under_an_equal_pointer.md`.

```c filename=a_resource_is_not_restored_under_an_equal_address.c
struct s { int *d; int n; };
void f(struct s **h, struct s *p) { }
```

```click
verifying "a_resource_is_not_restored_under_an_equal_address.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
void f(struct s** h, struct s* p) {
    owns *h;
    owns buf(*h);
    requires address(*h) == address(p);
} by { unfold(buf(*h)); fold(buf(p)); step_until(function.exit); close(); }
```

```expect
fail: access outside the subobject the pointer designates
```
