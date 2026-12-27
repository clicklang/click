```c filename=t.c
#include <stdlib.h>
int *mk(void);
int peek(int **a, int n) { return a[0] == 0; }
int f(int **a, int n) { int u; n = n - 1; free(a[n]); int *q = mk(); u = peek(a, n); free(q); return u; }
```

```click
verifying "t.c";
extern int32* mk() { produces result[0..1]; produces allocation(result, 4); ensures result != 0; }
int32 peek(int32** a, int32 n) { views a[0..n]; requires 1 <= n; ensures result == 0 or result == 1; } by { step_until(function.exit); close(); }
int32 f(int32** a, int32 n) { owns a[0..4]; requires 2 <= n and n <= 4; consumes allocation(a[n - 1], 4); consumes (a[n - 1])[0..1]; ensures result == 0 or result == 1; } by { step_until(function.exit); close(); }
```
