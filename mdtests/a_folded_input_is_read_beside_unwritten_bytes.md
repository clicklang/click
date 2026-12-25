# A folded resource is apart from another clause's unwritten bytes

```c filename=t.c
int f(int *p, int *z) {
    return z[1];
}
```

```click
verifying "t.c";

resource buf(z: int32*) {
    owns z[0..4];
}

int32 f(int32* p, int32* z) {
    owns uninitialized(p[0..4]);
    owns buf(z);
    ensures result == result;
}
```

```expect
pass
```
