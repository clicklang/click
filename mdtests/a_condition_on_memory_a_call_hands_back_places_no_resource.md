# A condition on memory a call hands back places no resource

The condition reads `y` after the call. The caller handed `y` away, so its earlier value 2
is no evidence that the condition holds.

```c filename=a_condition_on_memory_a_call_hands_back_places_no_resource.c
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

verifying "a_condition_on_memory_a_call_hands_back_places_no_resource.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x, int32 c) {
    consumes stash();
    produces cell(result.a);
    ensures *(x.a) == 2 implies result.a == x.a;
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
