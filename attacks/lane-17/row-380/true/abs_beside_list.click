verifying "abs_beside_list.c";
spec enum Links { Nil, Cons(Links) }
resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
            owns allocation(p, sizeof(struct node));
            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}
abstract resource queue(h: struct hd*);
extern void put(struct hd* h, struct node* p, struct node* r) { consumes x: list_at(p); owns queue(h); owns y: list_at(r); }
int32 f(struct hd* h, struct node* p, struct node* q, struct node* r) { consumes x: list_at(p); requires q == p; owns queue(h); owns y: list_at(r); ensures 0 == 0; } by { step(put, { x: x, y: y }); step_until(function.exit); close(); }
