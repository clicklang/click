# t

```c filename=t.c
#include <stdlib.h>
void put(int *p); void take(int *p); void nop(void); void destroy(int *p) { take(p); free(p); }
int go(void) { int *p = malloc(4); if (p == 0) return 0; *p = 5; unsigned long n = (unsigned long)p; put(p); take(p); int *q = malloc(4); if (q == 0) { free(p); return 0; } *q = 1; put(q); destroy(q); int r = *p; free(p); return r - 5; }
```

```click
verifying "t.c";
resource owner(p: int32*) { owns allocation(p, 4u64); owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in owner(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out owner(p); }
void destroy(int32* p) { consumes held(p); ensures true; } by { step(); unfold(owner(p)); step_until(function.exit); }
extern void nop() { ensures true; }
int32 go() { ensures result == 0; } by { step(); step(); if (p == 0) { step_until(function.exit); close(); } else { step_until(call(put, 0).entry); fold(owner(p)); step(); step(); unfold(owner(p)); step(); step(); if (q == 0) { step_until(function.exit); close(); } else { step_until(call(put, 1).entry); fold(owner(q)); step(); step(); step_until(function.exit); close(); } } }
```
