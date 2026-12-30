# A loan through an equal pointer in one branch keeps written bytes

The call may leave the bytes unwritten only if they were before.

```c filename=a_loan_through_an_equal_pointer_in_one_branch_keeps_written_bytes.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(unsigned char *p, unsigned char *q, int s) {
    if (s) {
        lend(q + 1, 1);
    }
    return p[1];
}
```

```click
verifying "a_loan_through_an_equal_pointer_in_one_branch_keeps_written_bytes.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(uint8* p, uint8* q, int32 s) {
    requires q == p;
    consumes p[0..7];
    consumes uninitialized(p[7..8]);
} by {
    branch {
        true => { step(); }
        false => { }
    }
    step_until(function.exit);
}
```

```expect
pass
```
