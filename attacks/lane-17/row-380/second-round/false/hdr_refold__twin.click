verifying "hdr_refold__twin.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
resource hbox(h: struct hd*) { owns *h; owns allocation(h, sizeof(struct hd)); }
extern void clear(struct hd* h, struct node* p) { consumes l(p); consumes *h; consumes allocation(h, sizeof(struct hd)); produces hbox(h);  }
int32 f(struct hd* h, struct node* p) { consumes l(p); consumes *h; consumes allocation(h, sizeof(struct hd)); produces hbox(h);  ensures 0 == 0; } by { step(); step(); step(clear); step_until(function.exit); close(); }
