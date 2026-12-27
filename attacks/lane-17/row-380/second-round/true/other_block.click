verifying "other_block.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void drop(struct node* p) { consumes l(p); }
int32 f(struct node* p, struct node* q) { consumes l(p); owns *q; owns allocation(q, sizeof(struct node));  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
