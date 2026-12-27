# An unwritten int past a returned range is left out of it

`r` is `q + 2`, which the returned range does not reach.

```c filename=t.c
void f(int *q, int *r, int i) {
}
```

```click
verifying "t.c";
void f(int32* q, int32* r, int32 i) {
    owns q[0..2];
    owns uninitialized(r[0..1]);
    requires i == 2;
    requires r == q + i;
}
```

```expect
pass
```
