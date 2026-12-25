# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int h(int *b, int *p) { int i = 0; int x = *b; free(p); while (i < 2) { *b = i; i = i + 1; } int y = *b; if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
int32 h(int32* b, int32* p) { owns b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }
```
```expect
pass
```
