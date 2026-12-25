# A struct store does not run into an object owned past the end of a global

`r` may point to another object that starts where `g` ends, as `k` shows.

```c filename=a.c
struct q { int a; int b; };
struct q s;
int g;
int h;
int f(int *r) {
    *(struct q *)(void *)&g = s;
    return 0;
}
int k(void) {
    return f(&h);
}
```

```click
verifying "a.c";
int32 f(int32* r) {
    views s;
    owns g;
    owns *r;
    requires r == &g + 1;
    ensures result == 0;
}
int32 k() {
    views s;
    owns g;
    owns h;
    requires (&h as (uint8*)) == (&g as (uint8*)) + 4;
    ensures result == 0;
}
```

```expect
fail: write to storage outside the owned footprint
```
