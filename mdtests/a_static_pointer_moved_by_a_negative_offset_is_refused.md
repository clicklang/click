# A static pointer moved by a negative offset is refused

The offset -1 was read as 4294967295, which made `p` differ from `&c[2]`.

```c filename=main.c
char c[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
char *p = c + 3 + -1;
int main(void) { return p == &c[2]; }
```

```click
verifying "main.c";

int32 main() {
    ensures result == 0;
}
```

```expect
fail: static pointer initializers currently support only null or the address
```
