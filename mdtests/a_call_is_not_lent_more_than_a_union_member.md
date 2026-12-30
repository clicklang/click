# A call is not lent more than a union member

`clear` writes four integers, and `&a->x` designates one.

```c filename=a.c
union value {
    int x;
    int w[4];
};

void clear(int *p);

int f(union value *a) {
    clear(&a->x);
    return 0;
}
```

```click
verifying "a.c";

extern void clear(int32* p) {
    owns p[0..4];
}

int32 f(union value* a) {
    owns *a;
}
```

```expect
fail: reaches outside the 4-byte subobject its pointer designates
```
