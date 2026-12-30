# Copying unwritten bytes ends a written claim

`init` filled `x`, and `memcpy` then carries the unwritten `u[1]` over `x[1]`.
The clause that holds `x` still names the same range, but no longer says that
its bytes are written.

```c filename=copying_unwritten_bytes_ends_a_written_claim.c
#include <string.h>
void init(int *p);
int f(int k) { int x[2]; int u[2]; init(x); u[0] = 1; memcpy(x, u, 8); return x[k]; }
```

```click
verifying "copying_unwritten_bytes_ends_a_written_claim.c";
extern void init(int32* p) { consumes uninitialized(p[0..2]); produces p[0..2]; } int32 f(int32 k) { requires 0 <= k; requires k < 2; ensures result == result; } by { step_until(function.exit); close(); }
```

```expect
fail: read of uninitialized storage
```
