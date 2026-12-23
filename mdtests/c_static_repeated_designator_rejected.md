# a repeated designator keeps nothing of the earlier initializer

The overridden initializer gave `q` the value 2, which the program never sees.

```c filename=c_static_repeated_designator_rejected.c
struct pair { int p; int q; };
struct outer { struct pair pair; int tail; };

static const struct outer whole = { .pair = { 1, 2 }, .pair = { 5 } };

int member(void) {
    return whole.pair.p * 10 + whole.pair.q;
}
```

```click
verifying "c_static_repeated_designator_rejected.c";

int member() { ensures result == 52; }
```

```expect
fail: 50 == 52
```
