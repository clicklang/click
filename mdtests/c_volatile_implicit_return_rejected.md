# A return cannot drop `volatile` implicitly

Only an explicit cast may drop `volatile`; an implicit conversion may not.

```c filename=t.c
int *f(volatile int *v) {
    return v;
}
```

```click
verifying "t.c";
int32* f(int32* v) { ensures 0 == 0; }
```

```expect
fail:t.c:2: cannot discard volatile qualification from a pointer initializer
```
