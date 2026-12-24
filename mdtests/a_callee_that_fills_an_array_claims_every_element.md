# A callee that fills an array claims every element

`init` produces `p[0..2]`, so a read at an index known only by its bounds is of
written bytes.

```c filename=a_callee_that_fills_an_array_claims_every_element.c
#include <string.h>
void init(int *p);
int f(int k) { int x[2]; int u[2]; init(x); u[0] = 1; return x[k]; }
```

```click
verifying "a_callee_that_fills_an_array_claims_every_element.c";
extern void init(int32* p) { consumes uninitialized(p[0..2]); produces p[0..2]; } int32 f(int32 k) { requires 0 <= k; requires k < 2; ensures result == result; } by { step_until(function.exit); close(); }
```

```expect
pass
```
