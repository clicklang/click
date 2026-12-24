# A call that owns part of a large range keeps the rest

A call may write every cell its callee owns and no other. The caller forgets
the values of the first and keeps the values of the second, at the exact
bounds of the owned range. The work does not depend on how many elements the
range has.

```c filename=a_call_that_owns_part_of_a_large_range_keeps_the_rest.c
void fill(int32 *p) {
    p[0] = 9;
}

int32 beside(int32 *p) {
    p[0] = 1;
    p[1] = 2;
    p[499999999] = 3;
    fill(p + 1);
    return p[0];
}
```

```click
verifying "a_call_that_owns_part_of_a_large_range_keeps_the_rest.c";

void fill(int32 *p) {
    owns p[0..499999998];
    ensures p[0] == 9;
}

int32 beside(int32 *p) {
    owns p[0..500000000];
    ensures result == 1;
    ensures p[0] == 1;
    ensures p[1] == 9;
    ensures p[499999999] == 3;
}
```

```expect
pass
```
