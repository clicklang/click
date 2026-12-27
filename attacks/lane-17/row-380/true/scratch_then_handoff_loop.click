verifying "scratch_then_handoff_loop.c";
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
extern int32* mk() { produces allocation(result, 4); produces result[0..1]; ensures result != 0; }
int32 f(struct hd* h, struct node* p, struct node* q, int32 n) { consumes x: list_at(p); requires q == p; requires 0 <= n; owns queue(h); ensures 0 == 0; } by { step(put, { x: x }); loop { invariant 0 <= n; decreases n;  initialize by close(); maintain by { step(); step(); step(); step(); close(); } } step_until(function.exit); close(); }
