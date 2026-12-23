# A pointer to an ended local can be overwritten

Copying or overwriting the pointer does not use its value.

```c filename=t.c
int f(int c) {
    int *p = 0;
    if (c > 0) {
        int x = 1;
        p = &x;
    }
    int *q = p;
    p = 0;
    return p == 0;
}
```

```click
verifying "t.c";

int32 f(int32 c) {
    ensures result == 1;
}
```

```expect
pass
```
