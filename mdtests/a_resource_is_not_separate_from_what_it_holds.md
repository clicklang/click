# A resource is not separate from what it holds

`lib(c, a)` holds `box(c)` and `a[0..1]`, so a clause may say it is separate from
neither. Two abstract resources may also be the same one, and a separation that
always holds may still be required or assumed.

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
    requires not separate(lib(c, a), box(c));
    requires not separate(lib(c, a), memory(a[0..1]));
    requires not separate(box(c), box(0));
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
