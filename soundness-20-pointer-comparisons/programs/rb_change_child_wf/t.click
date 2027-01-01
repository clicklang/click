verifying "t.c";
void f(struct t* o, struct t* w, struct t* p) { owns *p; requires p->l == o; ensures p->l == w; }
