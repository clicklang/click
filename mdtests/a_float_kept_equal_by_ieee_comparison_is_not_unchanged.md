# IEEE equality does not keep a float's representation

`look` may replace one zero by the other. Deciding the claim compares a float
read with the store before it.

```c filename=order.c
void look(float *p);
void f(float *p, float *q) { *q = 1.0f; look(p); }
```

```click
verifying "order.c";
extern void look(float *p) {
    owns p[0];
    ensures ieee_eq(p[0], old(p[0]));
}
void f(float *p, float *q) {
    owns p[0];
    owns q[0];
    ensures p[0] == old(p[0]);
}
```

```expect
fail: `ensures p[0] == old(p[0])` failed
```
