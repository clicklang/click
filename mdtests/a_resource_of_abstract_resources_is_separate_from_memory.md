# A resource of abstract resources is separate from memory

`lib(c)` owns only `box(c)`, so it names no memory either, and a contract cannot
deny that it is separate from `a[0..1]`.

```c filename=a.c
void put(int c, int *a);
int f(int c, int *a) { put(c, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource lib(c: int32) { owns box(c); }
extern void put(int32 c, int32* a) {
    owns lib(c);
    consumes a[0..1];
    ensures not separate(lib(c), memory(a[0..1]));
}
int32 f(int32 c, int32* a) {
    consumes a[0..1];
    owns lib(c);
    ensures 0 == 1;
} by {
    have separate(lib(c), memory(a[0..1])) by close();
    step();
    close();
}
```

```expect
fail: `lib` names no memory, so it is separate from every resource held beside it
```
