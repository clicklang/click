verifying "open_node.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void t(struct node* p) { requires p != 0; consumes l(p); produces *p; produces allocation(p, sizeof(struct node)); produces l(p->next); }
int32 f(struct node* p, struct node* q) { requires p != 0; consumes l(p); produces *p; produces allocation(p, sizeof(struct node)); produces l(p->next); requires q == p;  ensures 0 == 0; } by { step(t); step_until(function.exit); close(); }
