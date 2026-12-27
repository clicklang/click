verifying "iflist_to_abstract.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns lst(p->next); } }
abstract resource queue(h: struct hd*);
extern void put(struct hd* h, struct node* p) { consumes lst(p); owns queue(h); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes lst(p); requires p != 0; requires q == p; owns queue(h); ensures 0 == 0; } by { step(put); step_until(function.exit); close(); }
