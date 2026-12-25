# A resource placed by a pointer in a passed record keeps no earlier value

The memory `give` hands back is `y`, which the caller passed inside a record. The contract
says it holds 9, so the value 2 from before the call is gone.

```c filename=a_resource_placed_by_a_pointer_in_a_passed_record_keeps_no_earlier_value.c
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
    return y;
}
```

```click
resource cell(p: int32*) { owns *p; }
abstract resource stash();

verifying "a_resource_placed_by_a_pointer_in_a_passed_record_keeps_no_earlier_value.c";

extern void hide(int32* p) { consumes *p; produces stash(); }
extern struct pair give(struct pair x) {
    consumes stash();
    produces cell(result.a);
    ensures result == x;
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
