# A condition that is not known places no resource

Nothing says whether `k` is 0, so the contract does not say that the memory `give` hands
back is `y`.

```c filename=a_condition_that_is_not_known_places_no_resource.c
struct pair { int *a; int *b; };
void hide(int *p);
struct pair give(struct pair x, int c);
int f(int k) {
    int y = 2;
    int z = 3;
    struct pair u;
    struct pair r;
    u.a = &y;
    u.b = &z;
    hide(&y);
    r = give(u, k);
    return z;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_condition_that_is_not_known_places_no_resource.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x, int32 c) {
    consumes stash();
    produces cell(result.a);
    ensures c != 0 implies result.a == x.a;
    ensures *(result.a) == 9;
}

int32 f(int32 k) {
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
