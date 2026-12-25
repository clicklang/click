# A static pointer to an array plus an offset counts elements

`a + 4` in a static initializer is `&a[4]`, for a file-scope pointer, a
`static` local, a table of pointers, a member array and wider elements.

```c filename=main.c
int a[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
long wide[3] = { 1, 2, 3 };
struct S { int k; int t[4]; };
struct S s = { 9, { 1, 2, 3, 4 } };
int *p = a + 4;
int *q = a + 1 + 2;
int *r = s.t + 2;
long *w = wide + 2;
int *table[2] = { a + 1, a + 2 };
int main(void) {
    static int *local = a + 7;
    int same = p == &a[4];
    return *p * 10000 + *q * 1000 + *r * 100 + (int)*w * 10 + *local
        + same + *table[0] + *table[1];
}
```

```click
verifying "main.c";

int32 main() {
    ensures result == 54344;
}
```

```expect
pass
```
