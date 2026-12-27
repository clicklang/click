verifying "if_list__twin.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns lst(p->next); } }
extern void drop(struct node* p) { consumes lst(p); }
int32 f(struct node* p, struct node* q) { consumes lst(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
