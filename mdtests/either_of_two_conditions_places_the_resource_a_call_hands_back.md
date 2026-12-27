# Either of two conditions places the resource a call hands back

The caller passes 1, so one side of the `or` holds and the memory `give` hands back is `y`.

```c filename=either_of_two_conditions_places_the_resource_a_call_hands_back.c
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

verifying "either_of_two_conditions_places_the_resource_a_call_hands_back.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x, int32 c) {
    consumes stash();
    produces cell(result.a);
    ensures c == 0 or c == 1 implies result.a == x.a;
    ensures *(result.a) == 9;
}

int32 f() {
    ensures result == 9;
} by {
    step_until(call(give, 0).entry);
    step();
    unfold(cell(&y));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
