# A resource held an unknown number of times shows no memory

`count` may be zero, and then no instance of `cell(p)` is held. The control is
`a_resource_held_at_least_once_shows_its_memory.md`.

```c filename=t.c
int first(int *p, int count) {
    return *p;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
int32 first(int32* p, int32 count) {
    requires 0 <= count;
    owns count of cell(p);
    ensures 0 == 0;
}
```

```expect
fail: missing resource fact `views p[0]`
```
