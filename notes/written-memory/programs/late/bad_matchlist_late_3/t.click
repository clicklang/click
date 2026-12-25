verifying "t.c";
spec enum L { Nil, Cons(struct n*, L) }
resource ls(p: struct n*) { field m: L; match m { L::Nil => { fact p == 0; }, L::Cons(q, t) => { fact p != 0; fact q == p->next; owns uninitialized(p->v); owns p->next; owns r: ls(p->next); fact r.m == t; }, } }
int32 g(struct n* p) { consumes x: ls(p); ensures result == result; } by { branch { true => { step(); close(); } false => { } } match x.m { L::Nil => { unfold(x); close(); }, L::Cons(q, t) => { let { r: y } = unfold(x); step(); step(); step(); close(); }, } }
