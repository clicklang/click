verifying "if_flag__twin.c";
resource l(p: struct node*, k: int32) { if k == 1 { owns allocation(p, sizeof(struct node)); owns *p; } }
extern void dropk(struct node* p, int32 k) { consumes l(p, k); }
int32 f(struct node* p, struct node* q, int32 k) { consumes l(p, k); requires q == p;  ensures 0 == 0; } by { step(dropk); step_until(function.exit); close(); }
