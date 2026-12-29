# A sum on an array is a pointer sum

An array operand of `+` is the pointer to its first element, so a comparison
of two sums on one array compares pointers, not Integers.

```c filename=sum.c
struct s { int arr[4]; int b; };
struct s gs;
int ga[4];
int f(struct s *q, int n) {
    int a[4];
    a[0] = 3;
    return a[0];
}
```

```click
verifying "sum.c";
int32 f(struct s* q, int32 n) {
    requires 0 <= n and n <= 3;
    views *q;
    ensures result == 3;
} by {
    step();
    step();
    have a + n == a + n by { close(); }
    have a + n != a + (n + 1) by { close(); }
    have a[0] + n == n + 3 by { close(); }
    have q->arr + n == q->arr + n by { close(); }
    have ga + n == ga + n by { close(); }
    have gs.arr + 1 == gs.arr + 1 by { close(); }
    step();
    close();
}
```

```expect
pass
```
