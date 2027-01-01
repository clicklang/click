verifying "t.c";
int32 eq(int32* p, int32* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f(struct two* s) { owns *s; ensures result == 0 or result == 1; }
