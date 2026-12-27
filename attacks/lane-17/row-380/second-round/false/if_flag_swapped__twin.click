verifying "if_flag_swapped__twin.c";
resource l(k: int32, p: struct node*) { if k == 1 { owns allocation(p, sizeof(struct node)); owns *p; } }
resource w(p: struct node*, k: int32) { owns l(k, p); }
extern void dropk(struct node* p, int32 k) { consumes w(p, k); }
int32 f(struct node* p, struct node* q, int32 k) { consumes w(p, k); requires q == p;  ensures 0 == 0; } by { step(dropk); step_until(function.exit); close(); }
