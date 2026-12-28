# A resource held at least once shows a written value

`cell(p)` owns written memory, so a positive count of it shows that `*p` is defined.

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
    requires 1 <= count;
    owns count of cell(p);
    ensures defined(*p);
}
```

```expect
pass
```
