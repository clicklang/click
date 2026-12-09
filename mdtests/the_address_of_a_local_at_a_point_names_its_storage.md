# The address of a local at a point names its storage

Inside `at(point, ...)` in an `ensures`, `&w` and `&r` are the addresses of
the locals `w` and `r`, which the function takes the address of. The point
names a state where those locals are live. This used to be evaluated after
the return, where the locals no longer exist, and was refused with
"unbound variable `w`". The address now resolves from the state the point
names, as it would at that statement. Each local has one address for its
whole lifetime, so the address is the same at two points.

```c filename=a.c
struct pair { unsigned a; unsigned b; };
void use(unsigned *q) { }
void usep(struct pair *q) { }
unsigned g(unsigned x) {
    unsigned w = x;
    use(&w);
    struct pair r;
    r.a = x;
    usep(&r);
    return w;
}
```

```click
verifying "a.c";
void use(uint32 *q) { ensures true; }
void usep(struct pair *q) { ensures true; }
uint32 g(uint32 x) {
    ensures at(statement(1).exit, &w) != 0;
    ensures at(statement(0).exit, &w) == at(statement(1).exit, &w);
    ensures at(statement(4).exit, &r) != 0;
}
```

```expect
pass
```
