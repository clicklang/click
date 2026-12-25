verifying "list_push_sep_T.c";
spec enum Lst { Nil, Cons(int32, Lst), }
resource list(p: struct node*) { field model: Lst; match model { Lst::Nil => { fact p == 0; }, Lst::Cons(x, rest) => { owns p->val; owns p->next; owns tail: list(p->next); fact p != 0; fact p->val == x; fact tail.model == rest; }, } }
struct node* push(struct node* p, struct node* q, int32 x, int32* y) { consumes t: list(p); consumes q->val; consumes q->next; requires q != 0; requires separate(t, memory(*y)); requires separate(memory(q->val), memory(*y)); requires separate(memory(q->next), memory(*y)); produces r: list(result); } by { step(); step(); have separate(t, memory(*y)) by close(); let r = fold(list(q), { model: Lst::Cons(x, t.model), tail: t }); step_until(function.exit); close(); }
