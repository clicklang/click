# A parameter written at a constant is read at an index equal to it

`p[i]` is the element just written, because `i` is 4.

```c filename=t.c
int f(int *p, int i) { p[4] = 1; return p[i]; }
```

```click
verifying "t.c";
int32 f(int32* p, int32 i) {
    requires i == 4;
    consumes uninitialized(p[4..6]);
    produces uninitialized(p[4..6]);
} by {
    step_until(function.exit);
}
```

```expect
pass
```
