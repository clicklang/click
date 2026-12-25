# A second realloc before the first is checked is refused

If the first `realloc` succeeded, `p` is gone when the second one takes it.
Click used to crash here.

```c filename=a_second_realloc_before_the_first_is_checked_is_refused.c
int32 f() {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    int32* q = realloc(p, 8);
    int32* r = realloc(p, 16);
    if (q == 0) {
        if (r == 0) { free(p); return 1; }
        free(r);
        return 2;
    }
    free(q);
    return 3;
}
```

```click
verifying "a_second_realloc_before_the_first_is_checked_is_refused.c";

int32 f() {
    ensures true;
}
```

```expect
fail: malloc result was neither refined by a null check nor returned
```
