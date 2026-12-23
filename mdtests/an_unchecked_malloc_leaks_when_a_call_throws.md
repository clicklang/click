# An unchecked malloc leaks when a call throws

`may` can throw before `f` has compared the result of `malloc` with null.

```c filename=an_unchecked_malloc_leaks_when_a_call_throws.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    may(x);
    if (p == 0) { return 0; }
    *p = 1;
    free(p);
    return 0;
}
```

```click
verifying "an_unchecked_malloc_leaks_when_a_call_throws.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
}
```

```expect
fail: malloc result was neither refined by a null check nor returned
```
