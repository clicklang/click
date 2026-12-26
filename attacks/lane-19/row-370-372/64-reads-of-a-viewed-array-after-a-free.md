```c filename=a.c
#include <stdlib.h>
void look(int *q);
void f(int *b0, int *q, int **a, int n, int i) { free(b0); int r = 0; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; *q = 1; r = a[i] == q; }
```

```click
verifying "a.c";
extern void look(int32* q) { owns *q; }
void f(int32* b0, int32* q, int32** a, int32 n, int32 i) {
 consumes allocation(b0, 4); consumes b0[0..1];  owns *q; views a[0..n]; requires 0 <= i and i < n; requires n <= 1000;  
} by { step_until(function.exit); close(); }
```

```expect
pass
```
