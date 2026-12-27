verifying "hdr_if__twin.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void clear(struct hd* h, struct node* p) { consumes l(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd));  }
int32 f(struct hd* h, struct node* p) { consumes l(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd));  ensures 0 == 0; } by { step(); step(); step(clear); step_until(function.exit); close(); }
