verifying "hdr_store.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void put(struct hd* h, struct node* p) { consumes l(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd)); produces l(h->first); ensures h->first == p; }
int32 f(struct hd* h, struct node* p) { consumes l(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd)); produces l(h->first);  ensures 0 == 0; } by { step(); step(); step(put); step_until(function.exit); close(); }
