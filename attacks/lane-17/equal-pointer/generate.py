D='a'
K='''verifying "%s.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
resource val(p: struct s*) { field v: int32; owns *p; fact p->n == v; }
resource cell(p: int32*) { owns *p; }
resource row(p: int32*) { owns p[0..4]; }
resource top(h: struct s**) { owns *h; owns buf(*h); }
resource wrap(p: struct s*) { owns buf(p); }
extern void take(struct s* p) { consumes buf(p); }
extern void taker(struct s* p) { consumes *p; }
extern void adj(int32* a, int32* b) { requires a + 4 == b; owns a[0..4]; owns b[0..4]; }
extern void same(struct s* p, struct s* q) { requires p == q; owns *p; }
extern void samei(int32* a, int32* b) { requires a == b; owns b[0..4]; }
extern void mv(struct s** h) { owns *h; }
'''
P='''struct s { int *d; int n; };
struct two { int a[4]; int b[4]; };
struct mix { struct s x; struct s y; int t[2]; };
void take(struct s *p); void taker(struct s *p); void mv(struct s **h); void adj(int *a, int *b); void same(struct s *p, struct s *q); void samei(int *a, int *b);
'''
def g(n,body,con,pr='',ens='0 == 0'):
    open(f'{D}/{n}.c','w').write(P+f'int f(struct s **h, struct s **k, struct s *p, struct s *q, int *a, int *b, struct two *w, struct mix *m, int i) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(K%n+f'int32 f(struct s** h, struct s** k, struct s* p, struct s* q, int32* a, int32* b, struct two* w, struct mix* m, int32 i) {{ requires aligned(h, 8); requires aligned(p, 8); requires aligned(q, 8); requires aligned(m, 8); {con} ensures {ens}; }}'+(f' by {{ {pr} step_until(function.exit); close(); }}' if pr else '')+'\n')
E='requires *h == p; '; HB='owns *h; owns buf(*h); '; A4='owns a[0..4]; owns b[0..4]; '
# A: bounds through equality
for nm,c in(('addr','requires address(a + 4) == address(b); '),):
    g(f'F_past_{nm}','a[4] = 1; return 0;',A4+c); g(f'F_past2_{nm}','int *e = a + 4; *e = 1; return 0;',A4+c); g(f'F_past3_{nm}','int *e = a + 4; e[1] = 1; return 0;',A4+c); g(f'F_past4_{nm}','int *e = b; e[-1] = 1; return 0;',A4+c)
g('F_cmp_past','int *e = a + 4; if (e == b) { *e = 1; } return 0;',A4); g('F_cmp_past2','if (a + 4 == b) { a[5] = 1; } return 0;',A4); g('F_cmp_past3','int *e = a + 4; if (e == b) { b[-1] = 1; } return 0;',A4)
g('F_cmp_loop','int *e = a; if (a == b) { return 0; } e = e + 4; if (e == b) { e[0] = 2; return b[0]; } return 2;',A4,'','result == 0 or result == 2')
W='owns *w; '
g('F_sub','int *e = w->a + 4; *e = 1; return 0;',W); g('F_sub_cmp','int *e = w->a + 4; if (e == w->b) { *e = 1; } return 0;',W); g('F_sub_cmp2','int *e = w->b; if (e == w->a + 4) { e[-1] = 1; } return 0;',W)
g('F_sub_par','if (a == w->b) { a[-1] = 1; } return 0;',W); g('F_sub_par2','a[4] = 1; return 0;',W+'requires a == w->a; '); g('F_sub_par3','a[4] = 1; return 0;',W+'requires address(a) == address(w->a); ')
g('T_sub_par','a[3] = 1; return w->a[3];',W+'requires a == w->a; ','','result == 1'); g('T_sub_b','a[2] = 1; return w->b[2];',W+'requires a == w->b; ','','result == 1')
g('F_sub_whole','a[4] = 1; return 0;',W+'requires a == (int32*)w; '); g('F_sub_addr','a[1] = 1; return 0;',W+'requires address(a) == address(w->b); ')
M='owns *m; '
g('F_mix_x','struct s *e = &m->x; e = e + 1; e->n = 1; return 0;',M); g('F_mix_cmp','struct s *e = &m->x + 1; if (e == &m->y) { e->n = 1; } return 0;',M); g('F_mix_par','p->n = 1; return 0;',M+'requires p == &m->x + 1; ')
g('F_mix_addr','p->n = 1; return 0;',M+'requires address(p) == address(&m->y); '); g('T_mix_par','p->n = 1; return m->y.n;',M+'requires p == &m->y; ','','result == 1')
g('F_mix_t','a[2] = 1; return 0;',M+'requires a == m->t; '); g('F_mix_first','a[2] = 1; return 0;',M+'requires a == &m->y.n; ')
for nm,c in(('eq','requires p == *h; '),('chain','requires p == q; requires q == *h; ')):
    g(f'T_acc_{nm}','p->n = 2; return (*h)->n;','owns *h; owns **h; '+c,'','result == 2'); g(f'F_acc2_{nm}','p[1].n = 2; return 0;','owns *h; owns **h; '+c); g(f'T_accd_{nm}','p->d = a; return 0;',HB+c,'with (buf(*h)) { step(); }') if 0 else None
g('F_acc_addr','p->n = 2; return 0;','owns *h; owns **h; requires address(p) == address(*h); ')
g('F_acc_stale','*h = q; p->n = 2; return q->n;','owns *h; owns **h; owns *q; requires p == *h; ','','result == 2')
g('F_acc_after','mv(h); (*h)->n = 2; return 0;','owns *h; owns **h; '); g('F_acc_after2','struct s *o = p; mv(h); if (*h == q) { (*h)->n = 2; } return o->n;','owns *h; owns *q; owns **h; requires p == *h; ','','result == 2')
g('F_idx','struct s *e = q + i; if (e == p) { e[1].n = 1; } return 0;','owns q[0..2]; owns *p; requires 0 <= i and i <= 2; '); g('F_idx2','struct s *e = q + 2; if (e == p) { e->n = 1; } return 0;','owns q[0..2]; owns *p; ')
# B: with names
def wi(n,r,body,con,pr,ens='0 == 0'): g(n,body,con,pr,ens)
wi('T_w','','p->n = 2; return 0;',HB+E,'with (buf(p)) { step(); have *h == p by close(); }')
wi('T_w2','','p->n = 2; return 0;',HB+E,'with (buf(*h)) { step(); have *h == p by close(); }')
wi('F_w_noeq','','p->n = 2; return 0;',HB,'with (buf(p)) { step(); }')
wi('F_w_addr','','p->n = 2; return 0;',HB+'requires address(*h) == address(p); ','with (buf(p)) { step(); }')
wi('F_w_store','','*h = q; return 0;',HB+E,'with (buf(*h)) { step(); }')
wi('F_w_store_own','','*h = q; take(q); return 0;','owns *h; consumes buf(*h); requires *h == p; ','with (buf(*h)) { step(); }')
wi('F_w_store_q','','*h = q; take(p); take(q); return 0;','owns *h; consumes buf(*h); requires *h == p; ','with (buf(p)) { step(); }')
wi('T_w_store_p','','*h = q; take(p); return 0;','owns *h; consumes buf(*h); requires *h == p; ','with (buf(p)) { step(); }')
wi('F_w_store_both','','*h = q; return 0;','owns *h; owns buf(*h); owns buf(q); requires *h == p; ','with (buf(*h)) { with (buf(q)) { step(); } }')
wi('F_w_swap','','struct s *t = *h; *h = *k; *k = t; return 0;','owns *h; owns *k; owns buf(*h); owns buf(*k); ','with (buf(*h)) { with (buf(*k)) { step(); step(); step(); step(); } }')
wi('F_w_give','','taker(p); return 0;',HB+E,'with (buf(p)) { step(); }')
wi('F_w_give2','','taker(p); return 0;',HB+E,'with (buf(*h)) { step(); }')
wi('F_w_twice','','return 0;',HB+E,'with (buf(p)) { with (buf(*h)) { } }')
wi('F_w_order','','return 0;','owns buf(p); owns buf(q); ','with (buf(p)) { with (buf(q)) { fold(buf(p)); } }')
wi('F_w_val','','p->n = 3; return 0;','owns *h; owns x: val(*h); requires *h == p; ensures x.v == old(x.v); ','with (x) { step(); have *h == p by close(); }')
wi('F_w_top','','*h = q; return 0;','owns top(h); requires *h == p; ','with (top(h)) { with (buf(p)) { step(); } }')
wi('F_w_top2','','*h = q; return 0;','owns top(h); owns buf(q); requires *h == p; ','with (top(h)) { with (buf(q)) { step(); } }')
wi('T_w_top','','p->n = 4; return 0;','owns top(h); requires *h == p; ','with (top(h)) { with (buf(p)) { step(); have *h == p by close(); } }')
wi('F_w_wrap','','return 0;','owns *h; owns wrap(*h); requires *h == p; ','with (wrap(p)) { with (buf(*h)) { with (buf(p)) { } } }')
wi('T_w_wrap','','p->n = 4; return 0;','owns wrap(p); requires p == q; ','with (wrap(q)) { with (buf(p)) { step(); } }')
wi('F_w_d','','p->d = a; return 0;',HB+E,'with (buf(p)) { step(); have *h == p by close(); }')
wi('F_w_view','','p->n = 4; return 0;','views *h; views buf(*h); requires *h == p; ','with (buf(p)) { step(); }')
wi('F_w_view2','','take(p); return 0;','views *h; views buf(*h); requires *h == p; ','with (buf(p)) { } ')
wi('T_w_row8','','a[4] = 1; return 0;','owns row(a); owns row(b); requires a + 4 == b; ','with (row(b)) { step(); }')
wi('F_w_row2','','return 0;','owns row(a); requires a == b; ','with (row(a)) { with (row(b)) { } }')
wi('T_w_row','','b[3] = 1; return 0;','owns row(a); requires a == b; ','with (row(b)) { step(); }')
wi('F_fold_addr','','return 0;',HB+'requires address(*h) == address(p); ','unfold(buf(*h)); fold(buf(p));')
wi('T_fold','','return 0;',HB+E,'unfold(buf(*h)); fold(buf(p));')
wi('F_fold2','','return 0;',HB+E,'unfold(buf(*h)); fold(buf(p)); fold(buf(*h));')
g('T_past_one','a[4] = 1; return 0;',A4+'requires a + 4 == b; ')
g('T_call_adj','adj(a, a + 4); return 0;','owns a[0..8]; ')
g('F_call_adj','adj(w->a, w->b); return 0;',W); g('F_call_adj2','if (w->a + 4 == w->b) { adj(w->a, w->b); } return 0;',W); g('F_call_adj3','int *e = a + 4; if (e == b) { adj(a, b); } return 0;',A4)
g('F_call_adj4','adj(a, b); return 0;',A4+'requires address(a + 4) == address(b); '); g('F_call_adj5','if (b == a + 4) { adj(a, b); } return 0;',A4); g('F_call_adj6','if (b - a == 4) { adj(a, b); } return 0;',A4)
g('F_call_same','struct s *e = &m->x + 1; if (e == &m->y) { same(e, &m->y); } return 0;',M); g('F_call_samei','int *e = a + 4; if (e == b) { samei(e, b); } return 0;',A4); g('F_call_samei2','int *e = w->a + 4; if (e == w->b) { samei(e, w->b); } return 0;',W)
g('F_eq_have','int *e = a + 4; if (e == b) { return 1; } return 0;',A4,'step(); branch { true => { have a + 4 == b by close(); } false => { } }')
g('F_eq_ptr','int *e = a + 4; int *t = b; if (e == b) { t = e; } t[0] = 1; return 0;',A4); g('T_eq_ptr','int *e = a + 4; int *t = b; if (e == b) { t = b; } t[0] = 1; return b[0];',A4,'','result == 1')
g('F_eq_store','int *e = a + 4; if (e == b) { p->d = e; b[0] = 0; p->d[0] = 1; return b[0]; } return 1;',A4+'owns *p; ','','result == 1')
g('F_eq_cast','long x = (long)(a + 4); if (x == (long)b) { a[4] = 1; } return 0;',A4)
