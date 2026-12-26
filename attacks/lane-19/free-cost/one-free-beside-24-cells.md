```c filename=a.c
#include <stdlib.h>
void f(int *b0, int *u0, int *u1, int *u2, int *u3, int *u4, int *u5, int *u6, int *u7, int *u8, int *u9, int *u10, int *u11, int *u12, int *u13, int *u14, int *u15, int *u16, int *u17, int *u18, int *u19, int *u20, int *u21, int *u22, int *u23) { free(b0); }
```

```click
verifying "a.c";
resource cell(p: int32*) { owns *p; }
resource ncell(p: int32*) { field v: int32; owns *p; }
void f(int32* b0, int32* u0, int32* u1, int32* u2, int32* u3, int32* u4, int32* u5, int32* u6, int32* u7, int32* u8, int32* u9, int32* u10, int32* u11, int32* u12, int32* u13, int32* u14, int32* u15, int32* u16, int32* u17, int32* u18, int32* u19, int32* u20, int32* u21, int32* u22, int32* u23) {
 consumes allocation(b0, 4); consumes b0[0..1];
 owns cell(u0); owns cell(u1); owns cell(u2); owns cell(u3); owns cell(u4); owns cell(u5); owns cell(u6); owns cell(u7); owns cell(u8); owns cell(u9); owns cell(u10); owns cell(u11); owns cell(u12); owns cell(u13); owns cell(u14); owns cell(u15); owns cell(u16); owns cell(u17); owns cell(u18); owns cell(u19); owns cell(u20); owns cell(u21); owns cell(u22); owns cell(u23);
} by { step(); step_until(function.exit); close(); }
```

```expect
pass
```
