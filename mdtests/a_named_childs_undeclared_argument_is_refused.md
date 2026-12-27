# A resource body cannot name a variable of the function that folds it

`r` declares `p`, but its child's argument names `tmp`, a parameter of `f`. A
body reads only what its declaration binds, so the declaration is refused.

```c filename=undeclared_child_argument.c
int f(int *p, int *tmp) {
    return 0;
}
```

```click
verifying "undeclared_child_argument.c";

resource cell(q: int32*) {
    field v: int32;
    owns *q;
    fact *q == v;
}

resource r(p: int32*) {
    owns *p;
    owns c: cell(tmp);
}

int32 f(int32* p, int32* tmp) {
    ensures result == 0;
}
```

```expect
fail: unknown name `tmp` in `c: cell(tmp)` (resource `r` body)
```
