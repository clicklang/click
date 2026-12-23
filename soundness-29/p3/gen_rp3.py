exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_rp.py').read().split('# three contract shapes')[0])
O="7682d"
DD='int *same(int *p);\nvoid st(int *a, int v);\nstruct h { int *p; int k; };\nstruct h *wrap(int *p);\nstruct h mkh(int *p);\nvoid put(struct h *h, int *p);\n'
def u(n,b,k,pr,g,bad,sig='void',ks='',ck=''):
    for l,v in (('T',g),('F',bad)): cfd(O,'%s_%s'%(l,n),DD+'int f(%s) { %s }\n'%(sig,b),k+'int32 f(%s) { %s ensures result == %s; }%s\n'%(ks,ck,v,(' by { %s }'%pr) if pr else ''))
B='int x = 1; int *a = same(&x); *a = 7; return x;'
E3='step(); step(); step(); step();'
RC='resource c(q: int32*) { owns q[0..1]; fact q[0] == 1; }\n'
for nm,st in (('3','step(); step(); step();'),('4',E3),('u','step_until(statement(2).entry);')): u('res'+nm,B,RC+'extern int32* same(int32* p) { consumes p[0..1]; produces c(result); ensures result == p; ensures *result == old(*p); }\n',st+' unfold(c(a)); step_until(function.exit); close();',7,1)
DT='spec enum box { b(p: int32*), none, }\n'
for nm,en in {'dt':'ensures g(result) == b(p);','dtf':'ensures (match g(result) { b(q) => q == p, none => false });'}.items(): u(nm,B,DT+'function g(q: int32*) -> box { b(q) }\nextern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures *result == old(*p); %s }\n'%en,'',7,1)
u('dtr',B,DT+'resource c(q: int32*) { field v: box; owns q[0..1]; fact v == b(q); fact q[0] == 1; }\nextern int32* same(int32* p) { consumes p[0..1]; produces r: c(result); ensures r.v == b(p); }\n',E3+' unfold(c(a)); step_until(function.exit); close();',7,1)
u('dtr3',B,DT+'resource c(q: int32*) { field v: box; owns q[0..1]; fact v == b(q); fact q[0] == 1; }\nextern int32* same(int32* p) { consumes p[0..1]; produces r: c(result); ensures r.v == b(p); }\n','step(); step(); step(); unfold(c(a)); step_until(function.exit); close();',7,1)
u('cmp','int x = 1; int *a = same(&x); if (a != &x) { return 7; } *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures *result == old(*p); }\n','',7,1)
u('cmp2','int x = 1; int *a = same(&x); int *b = &x; if (a == b) { *a = 7; return x; } return 7;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures *result == old(*p); }\n','',7,1)
u('or','int x = 1; int *a = same(&x); *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p or result == p; ensures *result == old(*p); }\n','',7,1)
u('nn','int x = 1; int *a = same(&x); *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures *result == old(*p); ensures not (result != p); }\n','',7,1)
u('ad','int x = 1; int *a = same(&x); *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures (result as uint64) == (p as uint64); ensures same_allocation(result, p); }\n','',7,1)
u('off0','int x = 1; int *a = same(&x); *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p + 0; ensures *result == old(*p); }\n','',7,1)
u('offi','int x = 1; int *a = same(&x); *a = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures exists (i: int32) { i == 0 and result == p + i }; }\n','',7,1)
u('put','int x = 1; struct h w; w.p = 0; w.k = 0; put(&w, &x); *w.p = 7; return x;','extern void put(struct h* h, int32* p) { owns *h; owns p[0..1]; ensures h->p == p; ensures *p == old(*p); }\n','',7,1)
u('put2','int x = 1; struct h w; w.p = 0; w.k = 0; put(&w, &x); int *a = w.p; *a = 7; return x;','extern void put(struct h* h, int32* p) { owns *h; consumes p[0..1]; produces (h->p)[0..1]; ensures h->p == p; ensures (h->p)[0] == old(*p); }\n','',7,1)
u('put3','int x = 1; struct h w; w.p = 0; w.k = 0; put(&w, &x); w.p[0] = 7; w.k = 3; return x;','extern void put(struct h* h, int32* p) { owns *h; consumes p[0..1]; produces (h->p)[0..1]; ensures h->p == p; ensures (h->p)[0] == old(*p); }\n','',7,1)
u('wrap','int x = 1; struct h *w = wrap(&x); *w->p = 7; return x;','extern struct h* wrap(int32* p) { consumes p[0..1]; produces *result; produces (result->p)[0..1]; ensures result->p == p; }\n','',7,1)
u('wrap2','int x = 1; struct h *w = wrap(&x); w->p[0]++; w->p[0] += 5; return x;','extern struct h* wrap(int32* p) { consumes p[0..1]; produces *result; produces (result->p)[0..1]; ensures result->p == p; ensures (result->p)[0] == 1; }\n','',7,1)
u('two','int x = 1; int y = 1; int *a = same(&x); int *b = same(&y); *a = 7; *b = 8; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1)
u('twox','int x = 1; int y = 1; int *a = same(&x); int *b = same(&y); int *t = a; a = b; b = t; *a = 8; *b = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1)
u('parq','*b = 1; int *a = same(b); *a = 7; return *b;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1,'int *b','int32* b','owns b[0..1];')
u('parf','s->k = 1; int *a = same(&s->k); *a = 7; return s->k;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1,'struct h *s','struct h* s','owns *s;')
u('sw','int x = 1; int *a = same(&x); switch (n) { case 1: *a = 7; break; default: *a = 7; } return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1,'int n','int32 n')
u('cond','int x = 1; int *a = same(&x); n && (*a = 7); return n ? x : 7;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1,'int n','int32 n')
u('inn','int x = 1; { int *a = same(&x); *a = 7; } int z = x; return z;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','',7,1)
u('chr','int x = 1; int *a = same(&x); unsigned char *c = (unsigned char *)a; c[0] = 7; return x;','extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == 1; }\n','',7,1)
