# A requirement reads the parameter that hides a global

The parameter `g` hides the global `g` in the body and in the contract. The
requirement and `old(g)` are about the argument.

```c filename=hidden_global.c
int g = 1;

int next(int g) {
    g = g + 1;
    return g;
}

int read(int *g) {
    return *g;
}

int total(void) {
    return next(5) + g;
}
```

```click
verifying "hidden_global.c";

int32 next(int32 g) {
    requires g == 5;
    ensures result == 6;
    ensures result == old(g) + 1;
}

int32 read(int32* g) {
    views *g;
    requires *g == 5;
    ensures result == 5;
}

int32 total() {
    views g;
    requires g == 1;
    ensures result == 7;
}
```

```expect
pass
```
