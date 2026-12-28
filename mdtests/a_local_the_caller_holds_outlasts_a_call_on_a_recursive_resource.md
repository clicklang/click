# A local the caller holds outlasts a call on a recursive resource

`touch` may write any cell of `cells(p, n)`, which no finite set of ranges
lists. The caller never folded `x` into it and still holds `x` itself, so the
call cannot have written `x`, although the program takes its address.

```c filename=held_local.c
void touch(int *p) { *p = 5; }

int f(int *p) {
    int x = 3;
    int *q = &x;
    touch(p);
    return *q;
}
```

```click
verifying "held_local.c";

resource cells(p: int32*, n: int32) {
    if n > 0 {
        owns *p;
        owns cells(p + 1, n - 1);
    }
}

void touch(int32* p) {
    owns cells(p, 1);
} by {
    unfold(cells(p, 1));
    step();
    fold(cells(p, 1));
    step_until(function.exit);
    close();
}

int32 f(int32* p) {
    owns cells(p, 1);
    ensures result == 3;
}
```

```expect
pass
```
