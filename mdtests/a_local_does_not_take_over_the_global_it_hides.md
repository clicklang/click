# A local does not take over the global it hides

The assignment in `f` writes the local `g`, so `geti` still returns the 3 that
`seti` stored in the global. A call that writes the global must not leave the
local's name bound to the global's storage.

```c filename=shadowed_global.c
int g = 1;
void seti(int n) { g = n; }
int geti(void) { return g; }
int f(void) {
    int g = 7;
    seti(3);
    g = 4;
    return geti();
}
```

```click
verifying "shadowed_global.c";

void seti(int32 n) {
    owns g;
    ensures g == n;
}

int32 geti() {
    views g;
    ensures result == g;
}

int32 f() {
    owns g;
    ensures result == 4;
}
```

```expect
fail: ensures result == 4
```
