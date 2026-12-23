# An index whose byte distance wraps is outside the member array

The byte distance `536870912 * 8` is zero in a 32-bit word, but the element is
far past the four that `s->a` holds.

```c filename=t.c
struct s {
    long a[4];
    long b;
};

void f(struct s *s, int i) {
    long *q = s->a;
    q[i] = 2;
}
```

```click
verifying "t.c";
void f(struct s *s, int32 i) {
    owns *s;
    requires i == 536870912;
    ensures true;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
