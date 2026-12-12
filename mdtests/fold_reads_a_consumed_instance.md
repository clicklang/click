# A fold initializer reads the last model of a consumed instance

The tactic creates `b` after function entry without advancing C execution.
Then the call consumes `b` and returns a different resource at the same address.
The proof can read `b.tag` in both a tactic argument and a fold initializer. Only
unfolding the returned instance supplies the memory needed to fold.

```c filename=replace.c
void replace(int *p) {}
void caller(int *p) { replace(p); }
```

```click
verifying "replace.c";
spec enum Color { Red, Black }
resource box(p: int32*) {
    field tag: int32;
    field total: Integer;
    field color: Color;
    owns p[0..1];
}
tactic retag(p: int32*) {
    consumes original: box(p);
    produces b: box(p);
    ensures b.tag == 5;
    ensures b.total == 6;
    ensures b.color == Color::Red;
} by {
    unfold(original);
    let b = fold(box(p), { tag: 5, total: 6, color: Color::Red });
}
void replace(int32* p) {
    consumes b: box(p);
    produces fresh: box(p);
    ensures fresh.tag == 1;
} by {
    unfold(b);
    let fresh = fold(box(p), { tag: 1, total: 2, color: Color::Black });
}
tactic check_tag(n: int32) {
    requires n == 5;
    ensures n == 5;
} by { have n == 5; }
void caller(int32* p) {
    consumes original: box(p);
    produces restored: box(p);
    ensures restored.tag == 5;
    ensures restored.total == 6;
    ensures restored.color == Color::Red;
} by {
    let { b: b } = retag(p, { original: original });
    let { fresh: other } = step(replace, { b: b });
    check_tag(b.tag);
    unfold(other);
    let restored = fold(box(p), { tag: b.tag, total: b.total, color: b.color });
    step();
    close();
}
```

```expect
pass
```
