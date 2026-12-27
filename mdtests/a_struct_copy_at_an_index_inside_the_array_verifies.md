# A struct copy at an index inside the array verifies

The bounds check of a whole-struct copy uses what is known of the index, for the
element written, the element read, and the element returned.

```c filename=a.c
struct pair { int a; int b; };
struct pair table[3];
int f(int k) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[2];
    struct pair *p = a;
    int b = 1;
    *p = s;
    *(p + 1) = s;
    *(p + k) = s;
    struct pair z = *(p + k);
    return b;
}
struct pair pick(int k) {
    struct pair *p = table;
    return *(p + k);
}
```

```click
verifying "a.c";
int32 f(int32 k) {
    requires 0 <= k and k <= 1;
    ensures result == 1;
}
struct pair pick(int32 k) {
    views table[0..3];
    requires 0 <= k and k <= 2;
    ensures 0 == 0;
}
```

```expect
pass
```
