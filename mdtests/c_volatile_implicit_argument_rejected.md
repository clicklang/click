# An argument cannot drop `volatile` implicitly

Only an explicit cast may drop `volatile`; an implicit conversion may not.

```c filename=t.c
int g(const int *p) {
    return *p;
}

int f(volatile int *v) {
    return g(v);
}
```

```click
verifying "t.c";
int32 g(const int32* p) { views p[0..1]; ensures 0 == 0; }
int32 f(int32* v) { views v[0..1]; ensures 0 == 0; }
```

```expect
fail:t.c:6: cannot discard volatile qualification from a pointer initializer
```
