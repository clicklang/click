verifying "if_list_wrong_result__twin.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns lst(p->next); } }
extern void drop(struct node* p) { consumes lst(p); }
int32 f(struct node* p, struct node* q) { consumes lst(p); requires p != 0; requires q == p; ensures result == 7; } by { step(drop); }
