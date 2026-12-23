# A cell taken from the middle of a range and returned is part of it again

`f` owns `p[a..b]`, so that range is known to fit the 1,073,741,823 `int32`
cells one range may hold. `set` takes `p[m]` and gives it back. Nothing says
how long `p[a..m + 1]` is on its own, and nothing has to: only the whole range
is handed back.

```c filename=middle.c
void set(int *p, int m) { p[m] = 1; }
int f(int *p, int a, int m, int b) { set(p, m); return p[m]; }
```

```click
verifying "middle.c";
void set(int32* p, int32 m) {
    requires m < 2147483647;
    owns p[m..m + 1];
    ensures p[m] == 1;
}
int32 f(int32* p, int32 a, int32 m, int32 b) {
    requires a <= m and m < b;
    owns p[a..b];
    ensures result == 1;
}
```

```expect
pass
```
