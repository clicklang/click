# Two of an abstract resource are separate

`lib(c)` owns a `box(c)`, and `f` holds another beside it. Resources held side by
side are separate, so a contract cannot say these two are not.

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
    owns box(c);
    ensures not separate(lib(c), box(c));
}
int32 f(int32 c, int32* a) {
    owns lib(c);
    owns box(c);
    ensures 0 == 1;
} by {
    have separate(lib(c), box(c)) by close();
    step();
    close();
}
```

```expect
fail: `lib` names no memory, so it is separate from every resource held beside it
```
