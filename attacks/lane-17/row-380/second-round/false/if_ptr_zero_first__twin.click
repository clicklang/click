verifying "if_ptr_zero_first__twin.c";
resource l(p: struct node*) { if 0 != p { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void drop(struct node* p) { consumes l(p); }
int32 f(struct node* p, struct node* q) { consumes l(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
