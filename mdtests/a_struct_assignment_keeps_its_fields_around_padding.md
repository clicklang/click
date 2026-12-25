# A struct assignment keeps its fields around padding

Only byte 3, between the array and `b`, is unspecified after the copy.

```c filename=copy.c
struct s { char a[3]; int b; };
int f(void) {
    struct s d;
    struct s e;
    e.a[0] = 1;
    e.a[1] = 2;
    e.a[2] = 3;
    e.b = 4;
    d = e;
    return d.a[0] + d.a[2] * 10 + d.b * 100;
}
```

```click
verifying "copy.c";

int32 f() {
    ensures result == 431;
}
```

```expect
pass
```
