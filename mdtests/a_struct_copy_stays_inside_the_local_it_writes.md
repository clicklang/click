# A struct copy stays inside the local it writes

`&a` is a pointer to one `int`. Copying a whole `struct pair` there writes four
bytes past `a`, which a compiler may give to `b`, so `f` need not return 1.
The copy owes the bounds check that a store to one of its fields owes.

```c filename=a.c
struct pair { int a; int b; };
int f(void) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    int b = 1;
    int a = 1;
    *(struct pair *)(void *)&a = s;
    return b;
}
```

```click
verifying "a.c";
int32 f() { ensures result == 1; }
```

```expect
fail: is writable (8 bytes)
```
