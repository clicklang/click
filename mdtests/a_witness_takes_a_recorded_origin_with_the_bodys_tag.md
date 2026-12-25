# A fold takes a recorded origin with the body's tag

The control for `a_witness_takes_a_recorded_origin_only_with_the_bodys_tag_rejected.md`.
Here the word's recorded origin satisfies the body's equation, so `fold` closes
the body with it, and opening the resource again finds it: with the offset an
argument of the resource, written as a constant in the body, or equal to that
constant by a fact.

```c filename=witness_origin_same_tag.c
struct node { int v; unsigned long word; };
void init(unsigned long *n, int *q, unsigned long w) { n[0] = 8; }
void refold(unsigned long *n, int *q, unsigned long w) { n[0] = 8; }
void constant(struct node *n, struct node *q) { }
void by_fact(struct node *n, struct node *q, unsigned long c) { }
```

```click
resource h(n: uint64*, w: uint64, t: uint64) {
    owns n[0..1];
    let cell: int32* where w == address(cell) + t and n[0] == t;
}

resource packed(n: struct node*) {
    owns *n;
    let next: struct node* where n->word == address(next) + 8u64;
}

verifying "witness_origin_same_tag.c";

void init(uint64* n, int32* q, uint64 w) {
    requires w == address(q) + 8u64;
    consumes n[0..1];
    produces h(n, w, 8u64);
} by {
    step();
    fold(h(n, w, 8u64));
    step_until(function.exit);
    close();
}

void refold(uint64* n, int32* q, uint64 w) {
    requires w == address(q) + 8u64;
    owns h(n, w, 8u64);
} by {
    unfold(h(n, w, 8u64));
    step();
    fold(h(n, w, 8u64));
    step_until(function.exit);
    close();
}

void constant(struct node* n, struct node* q) {
    requires n->word == address(q) + 8u64;
    owns *n;
} by {
    fold(packed(n));
    let { next: x } = unfold(packed(n));
    have x == q by close();
    step_until(function.exit);
    close();
}

void by_fact(struct node* n, struct node* q, uint64 c) {
    requires c == 8u64;
    requires n->word == address(q) + c;
    owns *n;
} by {
    fold(packed(n));
    let { next: x } = unfold(packed(n));
    have x == q by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
