verifying "t.c";
int32 eq(char* p, char* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f(struct s* s) { owns *s; ensures result == 0 or result == 1; }
