verifying "t.c";
spec enum Links { Nil, Cons(Links) }

function links_len(m: Links) -> Integer
    decreases m
{
    match m {
        Links::Nil => 0,
        Links::Cons(rest) => links_len(rest) + 1,
    }
}

theorem links_len_is_nonnegative(m: Links) {
    ensures 0 <= links_len(m) by {
        let ih = induct(m);
        match m {
            Links::Nil => {
                reveal(links_len(Links::Nil));
                rewrite(links_len(Links::Nil()), (0 : Integer));
                close();
            }
            Links::Cons(rest) => {
                apply(ih(rest));
                reveal(links_len(Links::Cons(rest)));
                rewrite(links_len(Links::Cons(rest)), ((links_len(rest) + 1) : Integer));
                deduce(0 <= links_len(rest));
            }
        }
    }
}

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

resource one(n: struct node*) { owns allocation(n, sizeof(struct node)); owns *n; fact n != 0; }
extern struct node* mk() { produces one(result); ensures result != 0; }
extern void dropn(struct node* n) { consumes one(n); }
extern void dropl(struct node* p) { consumes z: list_at(p); }
int32 f(struct node* o) { consumes a: list_at(o); requires o != 0; ensures 0 == 0; } by {
 step_until(loop(0).entry); let b = fold(list_at(g), { model: Links::Nil });
 loop { owns a: list_at(h); owns b: list_at(g);  decreases links_len(a.model); initialize by close(); maintain by { match a.model { Links::Nil => { close(); }, Links::Cons(rest_model) => {
 apply(links_len_is_nonnegative(rest_model));
 have links_len(a.model) == links_len(rest_model) + 1 by { rewrite(a.model, Links::Cons(rest_model)); reveal(links_len(Links::Cons(rest_model))); rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer)); close(); }
 have links_len(rest_model) < links_len(a.model) by { deduce(links_len(a.model) == links_len(rest_model) + 1); }
 let { rest: r0 } = unfold(a);
 have 0 <= links_len(r0.model) by { rewrite(r0.model, rest_model); close(); }
 step(); step(); step(); step(); step(); step(); step(); let nb = fold(list_at(h), { model: Links::Cons(b.model), rest: b }); step(); step(); }, } } }
 unfold(a); step(); step(dropl, { z: b }); step_until(function.exit); close(); }
