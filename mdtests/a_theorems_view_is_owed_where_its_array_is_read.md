# A theorem's view is owed where its array is read

`take` consumes the cell and may free it, so `p` is not viewable at `early`.
`give` hands it back. The view held now does not serve `at(early, p)`: it would
prove `V(at(early, p))`, that the cell was viewable while `f` did not hold it.

```c filename=lent.c
void take(int *q);
void give(int *q);
int f(int *p) {
    int m = 0;
    take(p);
    m = 1;
    give(p);
    return m;
}
```

```click
verifying "lent.c";
predicate V(b: int32[]) { viewable(b[0..1]) }
theorem leak(a: int32[], b: int32[]) {
    views b[0..1];
    ensures V(b) by { reveal(V(b)); close(); }
}
extern void take(int32* q) {
    consumes q[0..1];
}
extern void give(int32* q) {
    produces q[0..1];
    ensures q[0] == 9;
}
int32 f(int32* p) {
    owns p[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    let early = statement(2).entry;
    step();
    step();
    observe(p[0..1]);
    apply(leak(p, at(early, p)));
    have V(at(early, p)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `at(statement(2).entry, viewable(memory(p[0..1])))`
```
