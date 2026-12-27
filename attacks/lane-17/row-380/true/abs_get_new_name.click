verifying "abs_get_new_name.c";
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
extern void put(struct hd* h, struct node* p) { consumes x: list_at(p); owns queue(h); }
extern struct node* take(struct hd* h) { owns queue(h); produces k: list_at(result); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; owns queue(h); ensures 0 == 0; } by { step(put, { x: x }); step(); let { k: k1 } = step(take, {}); step(); step(drop, { x: k1 }); step_until(function.exit); close(); }
