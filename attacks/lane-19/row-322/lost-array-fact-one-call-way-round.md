```c filename=a.c
#include <stdlib.h>
struct acct { int bal; int id; }; struct vec { int *data; int len; };
void log_msg(int *h); void log_val(int *h, int v); int next_id(int *h);
void f(int *h, int *a, int n) { log_msg(h); }
```

```click
import click::separation;
verifying "a.c";
abstract resource logger(h: int32*);
resource cell(p: int32*) { owns *p; }
resource acct(p: struct acct*) { field bal: int32; owns *p; fact p->bal == bal; fact p->bal >= 0; }
resource vec(p: struct vec*) { field len: int32; owns *p; owns p->data[0..4]; fact p->len == len; }
extern void log_msg(int32* h) { owns logger(h); }
extern void log_val(int32* h, int32 v) { owns logger(h); }
extern int32 next_id(int32* h) { owns logger(h); ensures result >= 0; }
void f(int32* h, int32* a, int32 n) { owns logger(h); owns a[0..n]; requires n >= 0; requires forall (k: int32) { 0 <= k and k < n implies a[k] == 7 }; ensures forall (k: int32) { 0 <= k and k < n implies a[k] == 7 }; } by { step(); have forall (k: int32) { 0 <= k and k < n implies a[k] == 7 } by { intro() { intro() { have a[k] == old(a[k]) by { close(); } close(); } } } step_until(function.exit); close(); }
```

```expect
pass
```
