# A call that writes a global keeps a local of its name

`f` declares a local `g` that hides the global `g`. The call to `seti` writes
the global and leaves the local alone, and the later assignment writes the
local and leaves the global alone.

```c filename=shadowed_global.c
int g = 1;
void seti(int n) { g = n; }
int geti(void) { return g; }
int f(void) {
    int g = 7;
    seti(3);
    g = g + 1;
    return geti() * 10 + g;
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
    ensures g == 3;
    ensures at(statement(1).exit, g) == 7;
    ensures result == 38;
}
```

```expect
pass
```
