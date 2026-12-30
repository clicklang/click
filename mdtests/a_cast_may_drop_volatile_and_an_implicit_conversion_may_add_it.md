# A cast may drop `volatile` and an implicit conversion may add it

The storage behind `p` is not itself declared `volatile`.

```c filename=t.c
int through(int *p) {
    volatile int *v = p;
    int *r = (int *)v;
    *r = 7;
    return *p;
}

int read(volatile int *v) {
    return *v;
}

int pass(int *p) {
    return read(p);
}
```

```click
verifying "t.c";
int32 through(int32* p) { owns p[0..1]; ensures result == 7; }
int32 read(int32* v) { views v[0..1]; ensures result == v[0]; }
int32 pass(int32* p) { views p[0..1]; ensures result == p[0]; }
```

```expect
pass
```
