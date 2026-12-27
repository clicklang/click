verifying "own_offset__twin.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p + 0, sizeof(struct node)); owns *p; } }
extern void drop(struct node* p) { consumes l(p); }
int32 f(struct node* p, struct node* q) { consumes l(p); requires q == p;  ensures 0 == 0; } by { step(drop); step_until(function.exit); close(); }
