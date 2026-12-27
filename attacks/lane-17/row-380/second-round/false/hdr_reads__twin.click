verifying "hdr_reads__twin.c";
spec enum Links { Nil, Cons(Links) }
resource list_at(p: struct node*) { field model: Links; match model { Links::Nil => { fact p == 0; }, Links::Cons(rest_model) => { owns allocation(p, sizeof(struct node)); owns *p; owns rest: list_at(p->next); fact p != 0; fact rest.model == rest_model; }, } }
extern void clear(struct hd* h, struct node* p) { consumes x: list_at(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd)); ensures h->first == 0; }
int32 f(struct hd* h, struct node* p) { consumes x: list_at(p); requires h != 0; owns *h; owns allocation(h, sizeof(struct hd)); requires h->first == p; ensures 0 == 0; } by { step(); step(); step(clear, { x: x }); step_until(function.exit); close(); }
