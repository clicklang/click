verifying "l.c";
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern struct bx *nw() { produces *result; ensures aligned(result, 8); }
extern int *nk() { produces *result; ensures aligned(result, 4); ensures *result == 2; }
extern void inc() { owns g3; ensures g3 == old(g3) + 1; }
int32 f(int32* o) { owns *o; ensures result == 5; } by { step(); step(); step(); step(); have *o == 5 by { close(); } }
