# An array member of a returned struct is not its neighbor

`same` returns a pointer to the member `right`. `left` holds the same type and
is the member beside it, but it is another address, so the claim that `same`
returned `left` is refused.

```c filename=returned_arrays.c
struct triple { int tag; int left[2]; int right[2]; };

struct triple make_triple(int x) {
    struct triple made;
    made.tag = 0;
    made.left[0] = x;
    made.left[1] = x;
    made.right[0] = x;
    made.right[1] = x;
    return made;
}

int *same(int *q) {
    return q;
}

int f(void) {
    return *same(make_triple(3).right);
}
```

```click
verifying "returned_arrays.c";

struct triple make_triple(int32 x) {
    ensures result.right[0] == x;
}

int32* same(int32* q) {
    ensures result == q;
}

int32 f() {
    ensures result == 3;
} by {
    step();
    step();
    step();
    have statement(0).call(same, 0).result == statement(0).call(make_triple, 0).result.left by {
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `statement(0).call(same, 0).result == statement(0).call(make_triple, 0).result.left`
```
