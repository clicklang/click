# Subtracting retyped pointers a whole element apart verifies

The byte offset is one `int`, so the distance is one element.

```c filename=t.c
int f(char *p) {
    int *a = (int *)(void *)p;
    int *b = (int *)(void *)(p + 4);
    return b - a == 1;
}
```

```click
verifying "t.c";

int32 f(char* p) {
    views p[0..8];
    ensures result == 1;
}
```

```expect
pass
```
