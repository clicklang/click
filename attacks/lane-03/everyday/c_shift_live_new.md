```c filename=t.c
#include <stdlib.h>
int *mk(void);
int peek(int **a, int n) { return a[0] == 0; }
int f(int **a, int k, int n, int j) { int u; int i; free(a[k]); for (i = k; i + 1 < n; i++) a[i] = a[i + 1]; int *q = mk(); u = peek(a, n - 1); free(q); return u; }
```

```click
verifying "t.c";
extern int32* mk() { produces result[0..1]; produces allocation(result, 4); ensures result != 0; }
int32 peek(int32** a, int32 n) { views a[0..n]; requires 1 <= n; ensures result == 0 or result == 1; } by { step_until(function.exit); close(); }
int32 f(int32** a, int32 k, int32 n, int32 j) { owns a[0..4]; consumes allocation(a[k], 4); consumes (a[k])[0..1]; requires 0 <= k and k < n; requires 2 <= n and n <= 4; requires 0 <= j and j < n - 1; requires j < 4; ensures result == 0 or result == 1; } by { step_until(loop(0).entry); loop { invariant k <= i and i < n; decreases n - i; } step_until(function.exit); close(); }
```
