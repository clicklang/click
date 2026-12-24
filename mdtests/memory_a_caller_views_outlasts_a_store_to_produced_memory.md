# Memory a caller views outlasts a store to produced memory

The cell `get` hands back is not the one `f` views, so neither `get` nor the
store changes `*k`.

```c filename=viewed_across_get.c
int *get(void);

int f(int **k) {
    int *b = *k;
    int *p = get();
    *p = 3;
    return b == *k;
}
```

```click
verifying "viewed_across_get.c";

extern int32* get() {
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32** k) {
    views k[0..1];
    ensures result == 1;
}
```

```expect
pass
```
