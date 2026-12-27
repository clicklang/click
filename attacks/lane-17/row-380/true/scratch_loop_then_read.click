verifying "scratch_loop_then_read.c";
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
extern int32* mk() { produces allocation(result, 4); produces result[0..1]; ensures result != 0; }
int32 f(struct node* p, int32 n) { owns x: list_at(p); requires 0 <= n; requires p != 0; ensures 0 == 0; } by { loop { invariant 0 <= n; decreases n; owns x: list_at(p); initialize by close(); maintain by { step(); step(); step(); step(); close(); } } match x.model { Links::Nil => { unfold(x); close(); }, Links::Cons(rm) => { let { rest: r0 } = unfold(x); step(); let x = fold(list_at(p), { model: Links::Cons(r0.model), rest: r0 }); step_until(function.exit); close(); }, } }
