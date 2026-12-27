# A returned struct is read inside its object

Returning `*p` copies a whole struct, so `k == 3` would read past `table`.

```c filename=a.c
struct pair { int a; int b; };
struct pair table[3];
struct pair f(int k) {
    struct pair *p = table;
    return *(p + k);
}
```

```click
verifying "a.c";
struct pair f(int32 k) {
    views table[0..3];
    requires 0 <= k and k <= 3;
    ensures 0 == 0;
}
```

```expect
fail: invalid memory access
```
