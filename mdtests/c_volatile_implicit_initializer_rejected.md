# An initializer cannot drop `volatile` implicitly

Only an explicit cast may drop `volatile`; an implicit conversion may not.

```c filename=t.c
int f(void) {
    volatile int v = 1;
    int *r = &v;
    return *r;
}
```

```click
verifying "t.c";
int32 f() { ensures 0 == 0; }
```

```expect
fail:t.c:3: cannot discard volatile qualification from a pointer initializer
```
