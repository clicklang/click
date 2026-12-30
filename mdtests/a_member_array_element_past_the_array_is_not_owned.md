# a member array element past the array is not owned

`i < 4` lets `q->a[i]` name the cell after `a`, which is `q->k`. The clause is
refused with the contract's facts, as `q->a[i..i+1]` is.

```c filename=t.c
struct in { int a[3]; int k; };
void set(struct in *q, int i, int x) { q->a[i] = x; }
```

```click
verifying "t.c";

void set(struct in* q, int32 i, int32 x) {
    requires 0 <= i and i < 4;
    owns q->a[i];
    ensures q->a[i] == x;
}
```

```expect
fail: reaches outside the 12-byte subobject
```
