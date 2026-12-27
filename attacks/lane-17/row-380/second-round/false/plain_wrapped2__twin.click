verifying "plain_wrapped2__twin.c";
resource l(p: struct node*) { owns allocation(p, sizeof(struct node)); owns *p; }
resource w(p: struct node*) { owns l(p); }
resource w2(p: struct node*) { owns w(p); fact p != 0; }
extern void drop(struct node* p) { consumes w2(p); }
int32 f(struct node* p, struct node* q) { consumes w2(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
