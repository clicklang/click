D='b'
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
s_=K
K=K.replace("extern void take(","resource rng(p: int32*, k: int32) { owns p[0..k]; }\nresource pr(p: struct s*, q: struct s*) { owns buf(p); owns buf(q); }\nresource ent(m: struct mix*) { owns *m; }\nresource sx(p: struct s*) { owns *p; }\nextern void takei(int32* p) { consumes *p; }\nextern void take(",1)
P=P+'void takei(int *p);\n'
E='requires *h == p; '; HB='owns *h; owns buf(*h); '; W='owns *w; '; M='owns *m; '
# same address, other bounds
for nm,mid in(('if','if (e == x) { %s } return 0;'),('plain','%s return 0;')):
    for k,(d,acc) in enumerate((('struct s *e = (struct s *)m; struct s *x = &m->x;','x[1].n = 1;'),('struct s *e = (struct s *)m; struct s *x = &m->x;','x = x + 1; x->n = 1;'),('int *e = (int *)w; int *x = w->a;','x[4] = 1;'),('int *e = (int *)w; int *x = w->a;','x[5] = 1;'),('int *x = (int *)w; int *e = w->b - 4;','x[0] = 1; e[0] = 2;'))):
        c=M if 'm->' in d else W
        g(f'F_sub_{nm}_{k}',d+' '+mid%acc,c)
        g(f'F_subh_{nm}_{k}',d+' '+mid%acc,c,('step(); step(); have e == x by close();' if nm=='plain' else 'step(); step(); branch { true => { have e == x by close(); } false => { } }'))
for i,(c,b) in enumerate((('requires a == w->a; requires b == a; ','b[4] = 1;'),('requires a == w->a; requires address(b) == address(w); requires b == a; ','b[4] = 1;'),('requires p == &m->x; requires q == p; ','q[1].n = 1;'),('requires p == &m->x; requires address(q) == address(m); requires q == p; ','q[1].n = 1;'))): g(f'F_subc_{i}',b+' return 0;',(W if 'w->' in c else M)+c)
g('T_subc','b[3] = 1; return w->a[3];',W+'requires a == w->a; requires b == a; ','','result == 1')
g('F_cond','int *e = i ? w->a : w->b; e[4] = 1; return 0;',W); g('F_cond2','int *e = w->a; if (i) { e = w->b; } e[4] = 1; return 0;',W); g('F_cond3','int *e = i ? w->a + 4 : w->b; e[0] = 1; return 0;',W)
g('T_null','if (p == q) { p->n = 1; } return 0;','owns *q; requires address(p) != address(q); ','') ; g('F_neq','if (p == q) { p[1].n = 1; } return 0;','owns *q; ')
g('T_eqc','if (p == q) { p->n = 1; } return 0;','owns *q; ')
# with, other arguments
R='owns rng(a, i); requires 1 <= i and i <= 4; '
g('T_r','a[0] = 1; return 0;',R+'requires a == b; ','with (rng(b, i)) { step(); }'); g('T_r_n','a[0] = 1; i = i - 1; return 0;',R,'with (rng(a, i)) { step(); step(); }'); g('F_r_n2','i = i - 1; takei(a + i); return 0;',R,'with (rng(a, i)) { step(); step(); }')
g('F_r_n3','i = 0; takei(a); return 0;','consumes rng(a, i); requires 1 <= i and i <= 4; ','with (rng(a, i)) { step(); step(); }')
g('T_r_p','a = a + 1; return 0;','owns rng(a, i); requires i == 2; ','with (rng(a, i)) { step(); }')
g('F_r_give','takei(b); return 0;',R+'requires a == b; ','with (rng(b, i)) { step(); }')
g('F_pr','return 0;','owns pr(p, q); requires *h == p; owns *h; ','with (pr(*h, q)) { with (buf(p)) { with (buf(*h)) { } } }'); g('F_pr2','take(q); return 0;','owns pr(p, q); requires *h == p; owns *h; ','with (pr(*h, q)) { with (buf(p)) { step(); } }')
g('F_pr3','*h = q; return 0;','owns pr(p, q); requires *h == p; owns *h; ','with (pr(p, q)) { with (buf(*h)) { step(); } }'); g('T_pr','p->n = 1; return 0;','owns pr(p, q); requires *h == p; owns *h; ','with (pr(*h, q)) { with (buf(p)) { step(); have *h == p by close(); } }')
g('F_pr4','struct s *t = *h; *h = q; q = t; return 0;','owns pr(p, q); requires *h == p; owns *h; ','with (pr(p, q)) { with (buf(*h)) { step(); step(); step(); step(); } }')
g('F_loop','int n = 0; while (n < 2) { n = n + 1; taker(*h); } return 0;',HB+E,'step(); step(); with (buf(p)) { if i == 0 { loop { decreases 2 - n; invariant 0 <= n and n <= 2; } } else { loop { decreases 2 - n; invariant 0 <= n and n <= 2; } } }')
g('F_open_two','return 0;','owns *h; owns *k; owns buf(*h); requires *h == p; requires *k == p; ','with (buf(*h)) { with (buf(*k)) { } }')
g('F_ent','struct s *x = &m->x; x[1].n = 1; return 0;','owns ent(m); ','step(); step(); with (ent(m)) { step(); }'); g('T_sx_unmeetable','p->n = 1; return 0;','owns sx(p); owns *m; requires address(p) == address(&m->x); ')
g('F_sx2','p[1].n = 1; return 0;','owns sx(p); requires p == q; ','with (sx(q)) { step(); }'); g('F_sx3','p->n = 1; return 0;','owns sx(q); requires address(p) == address(q); ','with (sx(p)) { step(); }')
g('F_after','p->n = 1; mv(h); (*h)->n = 1; return p->n;',HB+E,'with (buf(p)) { step(); have *h == p by close(); } step(); with (buf(*h)) { step(); }')
