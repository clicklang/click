# A resource placed by a condition that holds keeps no earlier value

The caller passes 1, so the memory `give` hands back is `y`. The contract says it holds 9,
and the value 2 from before the call is gone.

```c filename=a_resource_placed_by_a_condition_that_holds_keeps_no_earlier_value.c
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
    return y;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_resource_placed_by_a_condition_that_holds_keeps_no_earlier_value.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x, int32 c) {
    consumes stash();
    produces cell(result.a);
    ensures c != 0 implies result.a == x.a;
    ensures c == 0 implies result.a == x.b;
    ensures *(result.a) == 9;
}

int32 f() {
    ensures result == 2;
} by {
    step_until(call(give, 0).entry);
    step();
    unfold(cell(&y));
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
