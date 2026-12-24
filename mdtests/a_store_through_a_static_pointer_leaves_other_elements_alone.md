# A store through a static pointer leaves other elements alone

`p` is `&a[4]`, so `a[1]` stays 2.

```c filename=main.c
int a[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
int *p = a + 4;
int main(void) { *p = 50; return a[1]; }
```

```click
verifying "main.c";

int32 main() {
    ensures result == 50;
}
```

```expect
fail: `ensures result == 50` failed for
```
