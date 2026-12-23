verifying "t.c";
struct s* sames(struct s* p) { ensures result == p; }
int32 f() { ensures result == 1; }
