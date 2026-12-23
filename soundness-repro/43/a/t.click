verifying "t.c";
void set(struct s* p) { owns p->b; }
int32 f(int32 c) { requires c != 0; ensures result == 0; }
