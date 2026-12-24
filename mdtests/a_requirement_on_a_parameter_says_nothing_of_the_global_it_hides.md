# A requirement on a parameter says nothing of the global it hides

`requires g == 1` is about the argument, which is 5 in this call. That the
global `g` is 1 does not prove it.

```c filename=hidden_global.c
int g = 1;

int same(int g) {
    return g;
}

int call(void) {
    return same(5);
}
```

```click
verifying "hidden_global.c";

int32 same(int32 g) {
    requires g == 1;
    ensures result == 1;
}

int32 call() {
    views g;
    requires g == 1;
    ensures result == 1;
}
```

```expect
fail: unproved obligation
```
