# A conditional cannot test a standard macro only the compiler defines

Every C compiler defines `__STDC__`, so a compiled `f` returns 1. Click does
not define it. The conditional used to take the `#else` branch, and this
false claim verified.

```c filename=standard.c
int f(void) {
#ifdef __STDC__
    return 1;
#else
    return 2;
#endif
}
```

```click
verifying "standard.c";
int32 f() { ensures result == 2; }
```

```expect
fail: cannot test the standard macro `__STDC__`: C compilers define it
```
