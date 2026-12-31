# A byte range that may be empty shows no position

An empty range is held for free, so it says nothing about where its end lies.

```c filename=run.c
int f(int *y, int i) {
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) {
    views (y as (uint8*))[4..i];
    ensures defined((y as (uint8*)) + i);
}
```

```expect
fail: defined((y as (uint8 *) + i))
```
