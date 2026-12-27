# A resource at one of two places is known to be at neither

The contract says that `give` hands back `y` or `z`, not which one.

```c filename=a_resource_at_one_of_two_places_is_at_neither.c
struct pair { int *a; int *b; };
void hide(int *p);
struct pair give(struct pair x, int c);
int f(void) {
    int y = 2;
    int z = 3;
    struct pair u;
    struct pair r;
    u.a = &y;
    u.b = &z;
    hide(&y);
    r = give(u, 1);
    return z;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_resource_at_one_of_two_places_is_at_neither.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x, int32 c) {
    consumes stash();
    produces cell(result.a);
    ensures result.a == x.a or result.a == x.b;
    ensures *(result.a) == 9;
}

int32 f() {
    ensures result == 3;
} by {
    step_until(call(give, 0).entry);
    step();
    unfold(cell(&y));
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns cell(&y)`
```
