# A struct store does not run into a global owned through a pointer

`p` is `&h`, a separate object from `g` even at the next address.

```c filename=a.c
struct q { int a; int b; };
struct q s;
int g;
int h;
int f(int *p) {
    *p = 1;
    *(struct q *)(void *)&g = s;
    return 0;
}
```

```click
verifying "a.c";
int32 f(int32* p) {
    views s;
    owns g;
    owns *p;
    requires p == &h;
    requires (&h as (uint8*)) == (&g as (uint8*)) + 4;
    ensures result == 0;
}
```

```expect
fail: write to storage outside the owned footprint
```
