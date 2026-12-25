verifying "m_reclist_F.c";
spec enum L { Nil, Cons(int32, L), }
resource part(n: int32*, d: int32*) { field t: int32; views *n; owns d[0..*n]; }
resource list(p: struct node*, n: int32*) { field m: L; match m { L::Nil => { fact p == 0; }, L::Cons(x, r) => { owns p->next; owns p->arr; owns c: part(n, p->arr); owns t: list(p->next, n); fact c.t == x; fact t.m == r; fact p != 0; }, } }
void f(struct node* p, int32* n, int32* slot) { owns v: list(p, n); owns *n; requires *n == 1; requires separate(v, memory(*slot)); } by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }