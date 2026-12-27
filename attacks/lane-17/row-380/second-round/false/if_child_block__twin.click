verifying "if_child_block__twin.c";
resource blk(p: struct node*) { owns allocation(p, sizeof(struct node)); owns *p; }
resource l(p: struct node*) { if p != 0 { owns blk(p); owns l(p->next); } }
extern void drop(struct node* p) { consumes l(p); }
int32 f(struct node* p, struct node* q) { consumes l(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
