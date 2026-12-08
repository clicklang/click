# A refuted path can finish inside a resource scope

The path has no exit at which to restore the opened resource.

```c filename=demo.c
int demo(int n) { return n; }
```

```click
verifying "demo.c";

predicate is_zero(n: int32) { n == 0 }

resource zero(n: int32) {
    field tag: int32;
    fact is_zero(n);
}

int demo(int n) {
    owns r: zero(n);
    requires n != 0;
    ensures result == 42;
} by {
    with(r) {
        reveal(is_zero(n));
        close();
    }
}
```

```expect
pass
```
