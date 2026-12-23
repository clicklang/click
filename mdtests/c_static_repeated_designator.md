# a repeated designator overrides the whole earlier initializer

C11 6.7.9p19: the second initializer of a member or element replaces the first,
so the parts it omits are zero and not what the first one wrote.

```c filename=c_static_repeated_designator.c
struct pair { int p; int q; };
struct outer { struct pair pair; int tail; };

static const struct outer whole = { .pair = { 1, 2 }, .tail = 3, .pair = { 5 } };
static const struct pair pairs[2] = { [0] = { 1, 2 }, [1] = { 3, 4 }, [0] = { 6 } };

int member(void) {
    return whole.pair.p * 100 + whole.pair.q * 10 + whole.tail;
}

int element(void) {
    return pairs[0].p * 100 + pairs[0].q * 10 + pairs[1].q;
}

int local(void) {
    static const struct outer object = { .pair = { 1, 2 }, .pair = { 7 } };
    return object.pair.p * 10 + object.pair.q;
}
```

```click
verifying "c_static_repeated_designator.c";

int member() { ensures result == 503; }
int element() { ensures result == 604; }
int local() { ensures result == 70; }
```

```expect
pass
```
