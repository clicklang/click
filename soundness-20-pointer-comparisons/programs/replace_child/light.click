verifying "t.c";
void f(struct t* p, struct t* o, struct t* n) { owns *p;  requires p->l == o or address(p->l) != address(o); }
