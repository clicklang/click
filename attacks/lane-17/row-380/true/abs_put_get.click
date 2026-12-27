verifying "abs_put_get.c";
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
abstract resource held(h: struct hd*, p: struct node*);
extern void put(struct hd* h, struct node* p) { consumes x: list_at(p); produces held(h, p); }
extern void take(struct hd* h, struct node* p) { consumes held(h, p); produces k: list_at(p); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; produces k: list_at(p); ensures 0 == 0; } by { step(put, { x: x }); let { k: k } = step(take, {}); step_until(function.exit); close(); }
