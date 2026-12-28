# A subtraction of unrelated pointers needs evidence of a common allocation

```c filename=distance.c
long distance(const int *first, const int *last) {
    return last - first;
}
```

```click
verifying "distance.c";

int64 distance(const int32* first, const int32* last) {
    ensures true;
}
```

```expect
fail: `step()` requires an explicit prerequisite proof (pointer subtraction requires both pointers in one object, at a distance that fits ptrdiff_t (C11 6.5.6p9))
```
