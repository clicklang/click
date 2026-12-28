# A resource is not separate from the memory it owns

`lib(c, a)` owns `a[0..1]` as well as `box(c)`, so a clause may say that it is not
separate from `a[0..1]`. The separation an abstract resource always has may still
be required or assumed.

```c filename=a.c
int f(int c, int *a) { return 0; }
int g(int c, int *a) { return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource lib(c: int32, a: int32*) { owns box(c); owns a[0..1]; }
int32 f(int32 c, int32* a) {
    views lib(c, a);
    requires not separate(lib(c, a), memory(a[0..1]));
    ensures result == 0;
}
int32 g(int32 c, int32* a) {
    views box(c);
    requires separate(box(c), memory(a[0..1]));
    requires forall (k: int32) {
        0 <= k and k < 4 implies separate(box(k), memory(a[0..1]))
    };
    ensures result == 0;
}
```

```expect
pass
```
