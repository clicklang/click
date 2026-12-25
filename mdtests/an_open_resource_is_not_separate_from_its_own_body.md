# An open resource is not separate from its own body

`with` keeps the resource it opened listed beside the body, so the function
owns `cell(p)` and `*p` there. They are the same cell, not two.

```c filename=an_open_resource_is_not_separate_from_its_own_body.c
void f(int *p) { *p = 2; }
```

```click
verifying "an_open_resource_is_not_separate_from_its_own_body.c";

resource cell(p: int32*) {
    owns *p;
}

void f(int32* p) {
    owns cell(p);
} by {
    with (cell(p)) {
        have separate(cell(p), memory(*p)) by close();
        step();
    }
    step();
    close();
}
```

```expect
fail: could not establish `separate(cell(p), memory(p[0..1]))`
```
