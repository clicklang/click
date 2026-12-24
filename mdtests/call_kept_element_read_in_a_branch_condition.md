# A branch on an array element the call left alone

`zero` owns only `*a`, so the caller keeps the rest of `a[0..4]` across the
call. The branch condition reads `a[i]` after it, and naming that read asks
whether the caller kept the element. This must finish, whichever element `i`
selects.

```c filename=call_kept_element_read_in_a_branch_condition.c
void zero(int *p) {
    *p = 0;
}

int keep(int *a, int i, int j, int x) {
    zero(a);
    if (j < a[i]) {
        return x;
    }
    return x;
}
```

```click
verifying "call_kept_element_read_in_a_branch_condition.c";

void zero(int32* p) {
    owns *p;
    ensures *p == 0;
}

int32 keep(int32* a, int32 i, int32 j, int32 x) {
    requires 0 <= i and i < 4;
    requires 0 <= j and j < 4;
    owns a[0..4];
    ensures result == x;
}
```

```expect
pass
```
