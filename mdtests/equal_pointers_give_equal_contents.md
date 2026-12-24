# Equal pointers give equal contents

The control for `equal_addresses_do_not_give_equal_contents.md`, for each kind of
read. `step` compares the addresses in C. Its contract says that they are equal
only when `p` and `q` are one pointer, so the true branch gives `p == q`.

```c filename=equal_pointers.c
int same(int *p, int *q) { return 0; }
int same_b(unsigned char *p, unsigned char *q) { return 0; }
int same_l(long *p, long *q) { return 0; }
int same_d(double *p, double *q) { return 0; }
int same_f(float *p, float *q) { return 0; }
int step(int *p, int *q) { if (p == q) { return *p == *q; } return 1; }
```

```click
verifying "equal_pointers.c";

int32 same(int32 *p, int32 *q) {
    requires p == q;
    ensures p[0] == q[0];
}

int32 same_b(uint8 *p, uint8 *q) {
    requires p == q;
    ensures p[0] == q[0];
}

int32 same_l(int64 *p, int64 *q) {
    requires p == q;
    ensures p[0] == q[0];
}

int32 same_d(double *p, double *q) {
    requires p == q;
    ensures p[0] == q[0];
}

int32 same_f(float *p, float *q) {
    requires p == q;
    ensures p[0] == q[0];
}

int32 step(int32 *p, int32 *q) {
    views p[0..1];
    views q[0..1];
    requires p == q or address(p) != address(q);
    ensures result == 1;
}
```

```expect
pass
```
