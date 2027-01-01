verifying "t.c";
void f(struct t* o, struct t* w, struct t* p, struct root* r) { owns *p; owns *r; ensures 0 == 0; requires p->l == o or address(p->l) != address(o); }
