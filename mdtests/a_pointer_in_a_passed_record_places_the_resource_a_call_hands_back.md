# A pointer in a passed record places the resource a call hands back

The caller passes `&y` inside a record, and the contract says the result is that record, so
the memory `give` hands back is `y`. Nothing happens to `z`, which the caller still holds.

```c filename=a_pointer_in_a_passed_record_places_the_resource_a_call_hands_back.c
struct pair { int *a; int *b; };
void hide(int *p);
struct pair give(struct pair x);
int f(void) {
    int y = 2;
    int z = 3;
    struct pair u;
    struct pair r;
    u.a = &y;
    u.b = &z;
    hide(&y);
    r = give(u);
    return z;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_pointer_in_a_passed_record_places_the_resource_a_call_hands_back.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x) {
    consumes stash();
    produces cell(result.a);
    ensures result == x;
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
pass
```
