verifying "list_local_T.c";
spec enum Lst { Nil, Cons(int32, Lst), }
resource list(p: struct node*) { field model: Lst; match model { Lst::Nil => { fact p == 0; }, Lst::Cons(x, rest) => { owns p->val; owns p->next; owns tail: list(p->next); fact p != 0; fact p->val == x; fact tail.model == rest; }, } }
void f(struct node* p, int32* y) { owns t: list(p); requires separate(t, memory(*y)); ensures separate(t, memory(*y)); } by { step_until(function.exit); close(); }
