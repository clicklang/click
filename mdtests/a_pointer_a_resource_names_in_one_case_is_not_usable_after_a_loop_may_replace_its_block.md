# A pointer a resource names in one case is not usable after a loop may replace its block

A pass may free the block at `z` and put another one there. The cell `a->item` had
the name `z` before the loop, and that does not show that the block is still held.

```c filename=t.c
struct node { int value; };
struct owner { int n; struct node *item; };
void op(struct owner *o);
int f(struct owner *a, struct node *z) {
    int i = 0;
    while (i < 3) {
        op(a);
        i = i + 1;
    }
    return z == 0;
}
```

```click
verifying "t.c";
spec enum Maybe { None, Some(int32) }
resource opt(o: struct owner*) {
    field m: Maybe;
    field item: struct node*;
    match m {
        Maybe::None => {
            owns *o;
        },
        Maybe::Some(v) => {
            owns *o;
            fact o->item == item;
            owns *(o->item);
            owns allocation(o->item, 4);
        }
    }
}
extern void op(struct owner* o) { owns h: opt(o); }
int32 f(struct owner* a, struct node* z) { owns h: opt(a); requires h.item == z; requires z != 0; ensures 0 == 0; } by {
    step_until(loop(0).entry);
    loop { owns h: opt(a); invariant 0 <= i and i <= 3; decreases 3 - i;
      initialize by close(); maintain by { step(op, { h: h }); step(); close(); } }
    step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
