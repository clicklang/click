# A store through a pointer a call produced is not lost

`mk` hands back `o[0..1]`, holding the address of `x`. The store through `*o`
changes `x`.

```c filename=stored_through_produced.c
void mk(int **o, int *p);

int f(int **o) {
    int x = 1;
    mk(o, &x);
    **o = 2;
    return x;
}
```

```click
verifying "stored_through_produced.c";

extern void mk(int32** o, int32* p) {
    produces o[0..1];
    ensures *o == p;
}

int32 f(int32** o) {
    ensures result == 1;
}
```

```expect
fail: result == 1
```
