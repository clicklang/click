# A static initializer cannot drop `volatile` implicitly

Only an explicit cast may drop `volatile`; an implicit conversion may not.

```c filename=t.c
volatile int v;
int *r = &v;

int f(void) {
    return 0;
}
```

```click
verifying "t.c";
int32 f() { ensures 0 == 0; }
```

```expect
fail:t.c:2: cannot discard volatile qualification from a pointer initializer
```
