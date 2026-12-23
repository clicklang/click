# an equal address in a field does not pick a witness

One past the end of `x` can have the address of `y`. `n->word` holds that
address, which does not say which of the two pointers `h(n, y)` was closed with.

```c filename=witness_one_past_field.c
struct node { unsigned long word; int v; };
int own(struct node *n, int *y) { return 0; }
int two(struct node *n, int *x, int *y) { return 0; }
int run(void) {
    int x[1]; int y[1]; struct node n;
    x[0] = 3; y[0] = 4;
    n.v = 0;
    n.word = (unsigned long)(x + 1);
    if (n.word == (unsigned long)y) { own(&n, y); two(&n, x, y); return 7; }
    return 5;
}
```

```click
resource h(n: struct node*, p: int32*) {
    owns *n;
    let c: int32* where n->word == address(c) and c == p;
    owns c[0..1];
}
verifying "witness_one_past_field.c";
int32 own(struct node* n, int32* y) {
    requires n->word == address(y);
    consumes *n;
    consumes y[0..1];
    produces h(n, y);
    ensures n->word == old(n->word);
} by { fold(h(n, y)); step_until(function.exit); close(); }
int32 two(struct node* n, int32* x, int32* y) {
    requires n->word == address(x + 1);
    consumes h(n, y);
    produces *n;
    produces y[0..1];
    ensures x + 1 == y;
} by { unfold(h(n, y)); step_until(function.exit); close(); }

int32 run() {
    ensures result == 5;
}
```

```expect
fail: missing resource fact `owns y[0]`
```
