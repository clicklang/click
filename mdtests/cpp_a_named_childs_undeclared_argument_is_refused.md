# A C++ resource body cannot name a variable of the function that folds it

The C++ twin of `a_named_childs_undeclared_argument_is_refused.md`: `tmp` is a
parameter of `f`, not of `r`.

```cpp filename=undeclared_child_argument.cpp function=f profile=normal_only
int f(int* p, int* tmp) noexcept {
    return 0;
}
```

```click
verifying "undeclared_child_argument.cpp";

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
