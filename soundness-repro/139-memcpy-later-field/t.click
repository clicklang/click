verifying "t.c";
int32 get(struct s* v) { views *v; ensures 0 <= result; ensures result <= 1; }
int32 f() { ensures result == 1; }
