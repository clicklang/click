# A nullable argument is a conditional resource

The proof opens the resource where it knows that `p` is not null.

```c filename=t.c
int first(const int *p) { if (p == 0) return 0; return *p; }
```

```click
verifying "t.c";

resource int_or_null(p: const int32*) {
    if p != 0 {
        owns p[0..1];
    }
}

int32 first(const int32 *p) {
    views int_or_null(p);
    ensures p == 0 implies result == 0;
} by {
    if p == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(int_or_null(p));
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
