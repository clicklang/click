# An abstract resource keeps the memory it owns

The supported way for a library handle to hold a caller's memory: `kept(c, a)`
owns `a[0..1]`, so `put` takes it, `take` gives it back, and no contract needs
`contains`. A composite still contains the token its body owns.

```c filename=a.c
void put(int c, int *a);
void take(int c, int *a);
int f(int c, int *a) { put(c, a); take(c, a); *a = 7; return *a; }
int g(int c) { return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
abstract resource kept(c: int32, a: int32*) {
    field n: int32;
    owns a[0..1];
}
resource lib(c: int32) { owns box(c); }
extern void put(int32 c, int32* a) {
    consumes a[0..1];
    produces k: kept(c, a);
}
extern void take(int32 c, int32* a) {
    consumes k: kept(c, a);
    produces a[0..1];
}
int32 f(int32 c, int32* a) {
    owns a[0..1];
    ensures result == 7;
}
int32 g(int32 c) {
    owns lib(c);
    ensures contains(lib(c), box(c));
} by {
    observe(lib(c));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
