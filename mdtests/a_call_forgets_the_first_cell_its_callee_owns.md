# A call forgets the first cell its callee owns

`fill` owns `p[1..99999999]` of the caller and promises nothing about
`p[1]`, which it overwrites with 9. The caller may not keep the 2 it stored
there.

```c filename=a_call_forgets_the_first_cell_its_callee_owns.c
void fill(int32 *p) {
    p[0] = 9;
}

int32 inside(int32 *p) {
    p[1] = 2;
    fill(p + 1);
    return p[1];
}
```

```click
verifying "a_call_forgets_the_first_cell_its_callee_owns.c";

void fill(int32 *p) {
    owns p[0..99999998];
}

int32 inside(int32 *p) {
    owns p[0..100000000];
    ensures result == 2;
}
```

```expect
fail: unclosed goal
```
