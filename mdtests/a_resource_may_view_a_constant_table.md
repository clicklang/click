# A resource may view a constant table

Nothing can write a `static const` object, so its view needs no borrow to stay
stable.

```c filename=a_resource_may_view_a_constant_table.c
static const int limit = 3;

int read(const int *p) {
    return *p;
}

int run(void) {
    return read(&limit);
}
```

```click
resource cell(p: const int32*) {
    views *p;
}

verifying "a_resource_may_view_a_constant_table.c";

int32 read(const int32* p) {
    views cell(p);
} by {
    unfold(cell(p));
    step();
    close();
}

int32 run() {
    views limit;
} by {
    fold(cell(&limit));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
