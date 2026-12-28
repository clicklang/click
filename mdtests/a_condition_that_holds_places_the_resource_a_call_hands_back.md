# A condition that holds places the resource a call hands back

The contract says where the returned memory lies for each value of `c`. The caller passes
0, so it is `z`, and nothing happens to `y`, which the caller still holds.

```c filename=a_condition_that_holds_places_the_resource_a_call_hands_back.c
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
    hide(&z);
    r = give(u, 0);
    return y;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_condition_that_holds_places_the_resource_a_call_hands_back.c";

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
    unfold(cell(&z));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
