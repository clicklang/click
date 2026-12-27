# A store at the end of an array past 2 GiB is refused

The array's byte count does not fit an `int32`. Read as one it is negative, and
widened to 64 bits it would lie past every index.

```c filename=a.c
int f(long i) {
    signed char a[2200000000UL];
    int b = 1;
    a[i] = 3;
    return b;
}
```

```click
verifying "a.c";
int32 f(int64 i) { requires i == 2200000000; ensures result == 1; }
```

```expect
fail: may write outside `a`
```
