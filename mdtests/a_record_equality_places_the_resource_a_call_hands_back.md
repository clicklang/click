# A record equality places the resource a call hands back

The contract says in one conjunction that `result.p` is the pointer it was passed, so
the memory `pass` hands back is the memory it took. The call touches nothing else, and
`z` keeps its value while `stash` holds it.

```c filename=a_record_equality_places_the_resource_a_call_hands_back.c
struct slot { int *p; };
void hide(int *z);
struct slot pass(struct slot x);
void show(int *z);
int f(void) {
    int y = 2;
    int z = 3;
    struct slot a;
    struct slot r;
    a.p = &y;
    hide(&z);
    r = pass(a);
    show(&z);
    return z;
}
```

```click
abstract resource stash();
resource box(q: int32*) { owns *q; }

verifying "a_record_equality_places_the_resource_a_call_hands_back.c";

extern void hide(int32* z) { moves_in box(z); produces stash(); }
extern struct slot pass(struct slot x) {
    consumes box(x.p);
    produces box(result.p);
    ensures result.p == x.p and *result.p > 0;
}
extern void show(int32* z) { consumes stash(); moves_out box(z); }

int32 f() {
    ensures result == 3;
} by {
    step_until(call(hide, 0).entry);
    fold(box(&z));
    step();
    step_until(call(pass, 0).entry);
    fold(box(&y));
    step();
    step_until(call(show, 0).entry);
    step();
    unfold(box(&y));
    unfold(box(&z));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
