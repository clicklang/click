# An indexed element is separated through the whole range

`p` is alive only through the bytes the function views there, and whether
`p[i..i + 1]` lies in them depends on `i`. State the separation of the whole
ranges first; the elements' separation follows from it.

```c filename=t.c
int f(int *p, int i) {
    int a[10];
    a[0] = 1;
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32 *p, int32 i) {
    views p[0..10];
    requires 0 <= i;
    requires i < 10;
    ensures result == 0;
} by {
    step();
    step();
    have separate(memory(a[0..10]), memory(p[0..10])) by { close(); }
    have separate(memory(a[i..i + 1]), memory(p[i..i + 1])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
