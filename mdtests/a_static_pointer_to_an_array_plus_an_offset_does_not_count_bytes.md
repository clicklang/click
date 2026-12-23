# A static pointer to an array plus an offset does not count bytes

Four bytes past `a` is `a[1]`, which holds 2. C moves by four elements and
reads 5.

```c filename=main.c
int a[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
int *p = a + 4;
int main(void) { return *p; }
```

```click
verifying "main.c";

int32 main() {
    ensures result == 2;
}
```

```expect
fail: `ensures result == 2` failed for
```
