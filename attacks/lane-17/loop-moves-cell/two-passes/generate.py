H='''verifying "%s.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource buf2(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource cell2(p: int32*) { owns *p; }
resource out(h: struct s*) { owns buf(h); }
resource sp(h: struct s*, b: int32*) { owns *h; owns b[0..h->n]; }
resource sp2(h: struct s*, b: int32*) { owns *h; owns b[0..h->n]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void conv(struct s* h, int32* p) { consumes *p; consumes buf(h); produces buf2(h); ensures h->d == p; }
extern void wrap(struct s* h, int32* p) { consumes *p; consumes buf(h); produces out(h); ensures h->d == p; }
extern void open_(struct s* h, int32* p) { owns *p; consumes buf(h); produces *h; ensures h->d == p; }
extern void re(int32* q) { consumes cell(q); produces cell2(q); }
extern void grow(struct s* h, int32* b) { consumes *b; owns sp(h, b); ensures h->n == 1; }
extern void grow2(struct s* h, int32* b) { consumes *b; consumes sp(h, b); produces sp2(h, b); ensures h->n == 1; }
extern void swallowc(struct s* h, int32* p) { consumes cell(p); owns buf(h); ensures h->d == p; }
extern void sw_all(struct s* h, int32* p, int32 n) { requires 0 <= n; consumes p[0..n]; owns sp(h, p); ensures h->n == n; }
resource wb(h: struct s*, k: struct s*) { owns *h; owns h->d[0..1]; owns k[0..h->n]; }
extern void swk(struct s* h, struct s* k) { consumes *k; owns wb(h, k); ensures h->n == 1; }
resource opt(h: struct s*, p: int32*) { owns *h; owns p[0..h->n]; }
extern void swo(struct s* h, int32* p) { consumes *p; owns opt(h, p); ensures h->n == 1; }
extern void swr(struct s* h, int32* p) { consumes p[1..3]; owns buf(h); produces p[2..3]; ensures h->d == p + 1; }
extern void unswo(struct s* h, int32* p) { owns opt(h, p); produces *p; requires h->n == 1; ensures h->n == 0; }
extern void keep(struct s* h, int32* p) { owns *p; owns buf(h); }
'''
EC='''struct s { int *d; int n; };
struct w { int a; int b; long c; };
void swallow(struct s *h, int *p); void conv(struct s *h, int *p); void wrap(struct s *h, int *p); void open_(struct s *h, int *p);
void sw_all(struct s *h, int *p, int n); void swk(struct s *h, struct s *k); void swo(struct s *h, int *p); void swr(struct s *h, int *p); void unswo(struct s *h, int *p);
void re(int *q); void grow(struct s *h, int *b); void grow2(struct s *h, int *b); void swallowc(struct s *h, int *p);
void keep(struct s *h, int *p);
'''
def g(n,body,con,inv='',pr='',ens='0 == 0'):
    open(n+'.c','w').write(EC+'int f(struct s *h, struct s *k, int *p, int *q, int n) { int i = 0; while (i < 2) { i = i + 1; '+body+' } return 0; }\n')
    m=f'maintain by {{ {pr} }} ' if pr else ''
    open(n+'.click','w').write(H%n+f'int32 f(struct s* h, struct s* k, int32* p, int32* q, int32 n) {{ requires aligned(h, 8); requires aligned(k, 8); {con} ensures {ens}; }} by {{ step(); step(); loop {{ decreases 2 - i; invariant 0 <= i and i <= 2; {inv} {m}}} step_until(function.exit); close(); }}\n')
b='owns buf(h); owns *p; '
g('all_sym','sw_all(h, p, n);','requires 0 <= n; owns sp(h, p); owns p[0..n]; requires h->n == 0; ')
g('all_sym1','sw_all(h, p, n);','requires 1 <= n; owns sp(h, p); owns p[0..n]; requires h->n == 0; ')
g('ok_all_zero','sw_all(h, p, 0);','owns sp(h, p); owns *p; requires h->n == 0; ')
g('obj','swk(h, k);','owns wb(h, k); owns *k; requires h->n == 0; ')
g('opt','swo(h, p);','owns opt(h, p); owns *p; requires h->n == 0; ')
g('opt_nr','swo(h, p);','owns opt(h, p); owns *p; ')
g('ok_opt_back','swo(h, p); unswo(h, p);','owns opt(h, p); owns *p; requires h->n == 0; ')
g('opt_back_twice','swo(h, p); unswo(h, p); swo(h, p);','owns opt(h, p); owns *p; requires h->n == 0; ')
g('mid','swr(h, p);','owns buf(h); owns p[0..3]; ')
g('mid_alias','swallow(h, q);','owns buf(h); owns p[0..3]; requires q == p + 1; ')
g('sym_in','swallow(h, p + n);','owns buf(h); owns p[0..3]; requires 0 <= n; requires n < 3; ')
g('branch','if (n) { swallow(h, p); }',b,pr='step(); step_until(loop(0).back);' if 0 else '')
g('one_pass','if (i == 2) { swallow(h, p); }',b)
g('second_h','swallow(h, p); swallow(k, q);','owns buf(h); owns buf(k); owns p[0..1]; owns q[0..1]; requires n == 3; ')
g('eq_hk','swallow(k, p);','owns buf(h); owns *p; requires h == k; ')
g('ok_brk','if (n) { swallow(h, p); break; }','owns buf(h); consumes *p; ')
g('ok_ret','if (n) { swallow(h, p); return 1; }','owns buf(h); consumes *p; ')
g('ok_sym','p[n] = 1;','owns buf(h); owns p[0..3]; requires 0 <= n; requires n < 3; ')
g('ok_split','keep(h, p); keep(h, p + 1);','owns buf(h); owns p[0..3]; ')
g('field_al','swallow(h, p);','owns buf(h); owns *k; requires p == &k->n; ')
