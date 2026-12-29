# A resource held zero times shows no memory

`owns count of cell(p)` holds `count` instances of the body. With `count == 0`
there is none, so `first` may not read `*p`.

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
    requires count == 0;
    owns count of cell(p);
    ensures 0 == 0;
}
```

```expect
fail: missing resource fact `views p[0]`
```
