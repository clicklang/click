# A by-value argument is read at the function entry

`first` takes `struct pair` by value. Its proof receives the argument as an
input object, set up before the function's first step as part of the
function entry: the requirement `p.a <= 1000u32` and `old(p.a)` both read
that object's field at the entry point, so they are one value. Binding the
parameter copies the input into the body's own parameter object, the
function's first step; `p.a` at `statement(0).entry` reads that copy, which
holds the input's value.

```c filename=by_value_entry.c
struct pair { uint32 a; uint32 b; };

uint32 first(struct pair p) {
    return p.a;
}
```

```click
verifying "by_value_entry.c";

uint32 first(struct pair p) {
    requires p.a <= 1000u32;
    ensures result == p.a;
} by {
    have old(p.a) <= 1000u32;
    have at(statement(0).entry, p.a) == old(p.a);
    step();
}
```

```expect
pass
```
