verifying "if_wrapped2__twin.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
resource w(p: struct node*) { owns l(p); }
resource w2(p: struct node*) { owns w(p); }
extern void drop(struct node* p) { consumes w2(p); }
int32 f(struct node* p, struct node* q) { consumes w2(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
