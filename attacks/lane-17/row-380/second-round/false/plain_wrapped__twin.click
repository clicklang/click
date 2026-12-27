verifying "plain_wrapped__twin.c";
resource l(p: struct node*) { owns allocation(p, sizeof(struct node)); owns *p; }
resource w(p: struct node*) { owns l(p); }
extern void drop(struct node* p) { consumes w(p); }
int32 f(struct node* p, struct node* q) { consumes w(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
