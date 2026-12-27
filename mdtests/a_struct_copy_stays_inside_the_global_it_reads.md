# A struct copy stays inside the global it reads

`g` has four bytes and the copy reads eight.

```c filename=a.c
struct pair { int a; int b; };
int g;
int f(void) {
    struct pair s = *(struct pair *)(void *)&g;
    return 1;
}
```

```click
verifying "a.c";
int32 f() { views g; ensures result == 1; }
```

```expect
fail: viewable(
```
