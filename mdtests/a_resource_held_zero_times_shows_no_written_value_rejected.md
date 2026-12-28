# A resource held zero times shows no written value

Zero instances of `cell(p)` say nothing about `*p`, not even that it was ever
written. The control is `a_resource_held_at_least_once_shows_a_written_value.md`.

```c filename=t.c
int check(int *p, int count) {
    return 0;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
int32 check(int32* p, int32 count) {
    requires count == 0;
    owns count of cell(p);
    ensures defined(*p);
}
```

```expect
fail: `ensures defined(*p)` failed
```
