# A struct array index of any type stays in bounds

The bounds check of a struct array reads its index at the index's own type, for
a whole struct and for one field, in a local, a global and a caller's array.

```c filename=a.c
struct pair { int a; int b; };
struct pair table[3];
int locals(unsigned long k) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[2];
    int b = 1;
    *a = s;
    *(a + 1) = s;
    *(a + k) = s;
    struct pair z = *(a + k);
    a[k].a = 3;
    return b;
}
struct pair pick(unsigned char k) { return *(table + k); }
int field(struct pair *p, long k) { return p[k].b; }
int fill(void) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    unsigned long i;
    for (i = 0; i < 4; i++) { *(a + i) = s; }
    return b;
}
```

```click
verifying "a.c";
int32 locals(uint64 k) { requires k <= 1; ensures result == 1; }
struct pair pick(uint8 k) { views table[0..3]; requires k <= 2; ensures 0 == 0; }
int32 field(struct pair* p, int64 k) {
    views p[0..3];
    requires 0 <= k and k <= 2;
    ensures result == p[k].b;
}
int32 fill() { ensures result == 1; } by {
    step_until(loop(0).entry);
    loop { decreases 4 - i; invariant i <= 4; invariant b == 1; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
