# A call takes no cell past the end through a pointer equal at an offset

`d + 4` is `a + 5`, one past `a[1..5]`.

```c filename=t.c
void one(int *p);
void look(int *p);
void f(int *a, int *d) {
    one(d + 4);
}
```

```click
verifying "t.c";

extern void one(int32* p) {
    owns p[0..1];
}

extern void look(int32* p) {
    views p[0..1];
}

void f(int32* a, int32* d) {
    requires d == a + 1;
    owns a[1..5];
}
```

```expect
fail: missing resource fact `owns d[4]`
```
