verifying "swap_in.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void eat(struct node* p, struct node* q) { consumes l(p); owns l(q); }
int32 f(struct node* p, struct node* q) { consumes l(p); owns l(q);  ensures 0 == 0; } by { step(eat); step_until(function.exit); close(); }
