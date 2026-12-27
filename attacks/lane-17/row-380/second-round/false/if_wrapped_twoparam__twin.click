verifying "if_wrapped_twoparam__twin.c";
resource l(p: struct node*, k: int32) { if k == 1 { owns allocation(p, sizeof(struct node)); owns *p; } }
resource w(p: struct node*) { owns l(p, 1); }
extern void drop(struct node* p) { consumes w(p); }
int32 f(struct node* p, struct node* q) { consumes w(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
