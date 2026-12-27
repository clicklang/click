verifying "loop_pop_call__twin.c";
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
function links_len(m: Links) -> Integer
    decreases m
{ match m { Links::Nil => 0, Links::Cons(rest) => links_len(rest) + 1, } }
theorem links_len_is_nonnegative(m: Links) {
    ensures 0 <= links_len(m) by {
        let ih = induct(m);
        match m {
            Links::Nil => { reveal(links_len(Links::Nil)); rewrite(links_len(Links::Nil()), (0 : Integer)); close(); }
            Links::Cons(rest) => { apply(ih(rest)); reveal(links_len(Links::Cons(rest))); rewrite(links_len(Links::Cons(rest)), ((links_len(rest) + 1) : Integer)); deduce(0 <= links_len(rest)); }
        }
    }
}
extern struct node* pop(struct node* p) { requires p != 0; consumes x: list_at(p); produces k: list_at(result); ensures old(x.model) == Links::Cons(k.model); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { loop { owns x: list_at(p); decreases links_len(x.model); initialize by close(); maintain by { let { k: k1 } = step(pop, { x: x }); step(); apply(links_len_is_nonnegative(k1.model)); have links_len(x.model) == links_len(k1.model) + 1 by { rewrite(x.model, Links::Cons(k1.model)); reveal(links_len(Links::Cons(k1.model))); rewrite(links_len(Links::Cons(k1.model)), ((links_len(k1.model) + 1) : Integer)); close(); } close(); } } unfold(x); step_until(function.exit); close(); }
