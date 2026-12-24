# A static pointer to a row plus an offset is refused

`m + 1` moves by a whole row, which the initializer does not support.

```c filename=main.c
int m[3][2] = { { 1, 2 }, { 3, 4 }, { 5, 6 } };
int *p = &(m + 1)[1];
int main(void) { return *p; }
```

```click
verifying "main.c";

int32 main() {
    ensures result == 5;
}
```

```expect
fail: static pointer initializers currently support only null or the address
```
