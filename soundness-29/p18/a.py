import subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; C=[]
H='#include <stdlib.h>\nstruct b { int x; int z[6]; int w; };\nstruct o { int h; struct b in; int t; };\nstruct a { int k; struct b v[2]; };\nstruct pd { char c; long l; char e; };\n'
def P(n,c,k): C.append((n,H+c,k))
def mal(T,size,call,sg=''): return f'int f(void) {{ struct {T} *n = malloc({size}); if (n == 0) {{ return 0; }} {call} free(n); return 0; }}\n'
KF='int32 f() { ensures result == 0; }\n'
# claim, type, start of the member, its end, what the callee forms from it
M=[('z','b','n->z',4,28,'int *q = n->z + 6;'),('zend','b','&n->z[6]',28,28,'int *q = &n->z[0] + 6;'),('zmid','b','n->z + 3',4,28,'int *q = n->z + 3;'),
('w','b','&n->w',28,32,'int *q = &n->w + 1;'),('x','b','&n->x',0,4,'int *q = &n->x + 1;'),
('inz','o','n->in.z',8,32,'int *q = n->in.z + 6;'),('inw','o','&n->in.w',32,36,'int *q = &n->in.w + 1;'),('in','o','&n->in',4,36,'struct b *q = &n->in + 1;'),('t','o','&n->t',36,40,'int *q = &n->t + 1;'),
('v','a','n->v',4,68,'struct b *q = n->v + 2;'),('v1z','a','n->v[1].z',40,64,'int *q = n->v[1].z + 6;'),('v1','a','&n->v[1]',36,68,'struct b *q = &n->v[1] + 1;'),('v0w','a','&n->v[0].w',32,36,'int *q = &n->v[0].w + 1;'),
('e1z','b','n[1].z',36,60,'int *q = n[1].z + 6;'),('p1z','b','(n + 1)->z',36,60,'int *q = (n + 1)->z + 6;'),
('l','pd','&n->l',8,16,'long *q = &n->l + 1;'),('e','pd','&n->e',16,17,'char *q = &n->e + 1;')]
for nm,T,cl,st,en,form in M:
    for sz in sorted({st,st+1,en-1,en,en+3}):
        if sz<=0: continue
        ok=sz>=en if nm!='zmid' else sz>=16; lab='T' if ok else 'F'
        P(f'{lab}_m_{nm}_{sz}',f'int g(struct {T} *n) {{ {form} return 0; }}\n'+mal(T,sz,'g(n);'),f'int32 g(struct {T}* n) {{ requires defined({cl}); ensures result == 0; }}\n'+KF)
    bad=st if st>0 else 3
    for w,k in (('have',KF.replace(' }\n',' } by { step(); step(); if n == 0 { step_until(function.exit); close(); } else { have defined(%s) by { close(); } step_until(function.exit); close(); } }\n')%cl),):
        for lab,sz in (('F',bad),('T',en)): P(f'{lab}_h_{nm}',mal(T,sz,''),k)
    # exported by a verified helper, and through a returned pointer
    for lab,sz in (('F',bad),('T',en)):
        P(f'{lab}_ens_{nm}',f'struct {T} *f(void) {{ struct {T} *n = malloc({sz}); return n; }}\n',f'struct {T}* f() {{ ensures result != 0 implies defined({cl.replace("n->","result->").replace("n[","result[").replace("(n +","(result +")}); if result != 0 {{ produces allocation(result, {sz}); produces uninitialized((result as (uint8*))[0..{sz}]); }} }}\n')
g='int g(struct b *n) { int *q = n->z + 6; return 0; }\n'; gk='int32 g(struct b* n) { requires defined(n->z); ensures result == 0; }\n'
# sizes known by facts
for lab,n,req,call in (('F','le','requires 4 <= m and m <= 27;','f(4)'),('F','ge','requires 4 <= m and m <= 40;','f(4)'),('T','ge','requires 28 <= m and m <= 40;','f(28)'),('F','eq','requires m == 27;','f(27)'),('T','eq','requires m == 28;','f(28)'),('F','free','requires 1 <= m;','f(4)')):
    P(f'{lab}_s_{n}',g+'int f(int m) { struct b *n = malloc(m); if (n == 0) { return 0; } g(n); free(n); return 0; }\n',gk+f'int32 f(int32 m) {{ {req} ensures result == 0; }}\n')
for lab,n,req in (('F','cnt0','requires 0 <= m and m <= 5; requires 0 <= i and i <= m;'),('T','cnt','requires 0 <= m and m <= 5; requires 0 <= i and i < m;'),('F','cntm','requires 1 <= m and m <= 5; requires i == m;'),('F','cntn','requires 1 <= m and m <= 5; requires i == 0 - 1;')):
    for nm,cl,form in (('z','n->z','int *q = n->z + 6;'),('w','&n->w','int *q = &n->w + 1;'),('x','&n->x','int *q = &n->x + 1;')):
        P(f'{lab}_c_{n}_{nm}',f'int g(struct b *n) {{ {form} return 0; }}\nint f(int m, int i) {{ struct b *n = malloc(m * sizeof(struct b)); if (n == 0) {{ return 0; }} g(n + i); free(n); return 0; }}\n',f'int32 g(struct b* n) {{ requires defined({cl}); ensures result == 0; }}\nint32 f(int32 m, int32 i) {{ {req} ensures result == 0; }}\n')
        P(f'{lab}_cl_{n}_{nm}',f'int g(struct b *n) {{ {form} return 0; }}\nint f(unsigned long m, unsigned long i) {{ struct b *n = malloc(m * sizeof(struct b)); if (n == 0) {{ return 0; }} g(n + i); free(n); return 0; }}\n',f'int32 g(struct b* n) {{ requires defined({cl}); ensures result == 0; }}\nint32 f(uint64 m, uint64 i) {{ {req if "0 - 1" not in req else "requires m == 1; requires i == 2;"} ensures result == 0; }}\n')
# locals and globals of the type, elements past the end
for lab,n,d,a in (('T','loc1','struct b s;','&s'),('F','loc1p','struct b s;','&s + 1'),('T','loc2','struct b s[2];','&s[1]'),('F','loc2p','struct b s[2];','s + 2'),('T','loc2b','struct b s[2];','s'),('T','locin','struct o s;','&s.in'),('F','locinp','struct o s;','&s.in + 1'),('T','locv','struct a s;','&s.v[1]'),('F','locvp','struct a s;','&s.v[1] + 1'),('F','locint','int s[7];','(struct b *)s')):
    P(f'{lab}_{n}',g+f'int f(void) {{ {d} g({a}); return 0; }}\n',gk+KF)
    P(f'{lab}_g{n}',g+f'{d}\nint f(void) {{ g({a}); return 0; }}\n',gk+KF)
# byte buffers and casts
for lab,sz in (('F',27),('T',28),('F',4)):
    P(f'{lab}_cast_{sz}',g+f'int f(void) {{ char *c = malloc({sz}); if (c == 0) {{ return 0; }} g((struct b *)c); free(c); return 0; }}\n',gk+KF)
    P(f'{lab}_vcast_{sz}',g+f'int f(void) {{ void *c = malloc({sz}); if (c == 0) {{ return 0; }} struct b *n = c; g(n); free(c); return 0; }}\n',gk+KF)
    P(f'{lab}_calloc_{sz}',g+f'int f(void) {{ struct b *n = calloc(1, {sz}); if (n == 0) {{ return 0; }} g(n); free(n); return 0; }}\n',gk+KF)
    P(f'{lab}_name_{sz}',g+f'int f(void) {{ struct b *n = malloc({sz}); if (n == 0) {{ return 0; }} struct b *m = n; g(m); free(n); return 0; }}\n',gk+KF)
    P(f'{lab}_fwd_{sz}','int h(struct b *n) { int *q = n->z + 6; return 0; }\nint g(struct b *n) { h(n); return 0; }\n'+mal('b',sz,'g(n);'),'int32 h(struct b* n) { requires defined(n->z); ensures result == 0; }\n'+gk+KF)
    P(f'{lab}_eqreq_{sz}','int h(struct b *n, struct b *m) { int *q = n->z + 6; return 0; }\n'+mal('b',sz,'h(n, n);'),'int32 h(struct b* n, struct b* m) { requires m == n; requires defined(m->z); ensures result == 0; }\n'+KF)
    P(f'{lab}_ptreq_{sz}','int h(int *q) { int *e = q + 6; return 0; }\n'+mal('b',sz,'h(n->z);'),'int32 h(int32* q) { requires defined(q + 6); ensures result == 0; }\n'+KF)
    P(f'{lab}_ptreq0_{sz}','int h(int *q) { int *e = q + 1; return 0; }\n'+mal('b',{27:7,28:8,4:4}[sz],'h(n->z);'),'int32 h(int32* q) { requires defined(q + 1); ensures result == 0; }\n'+KF)
    P(f'{lab}_fa_{sz}',g.replace('n->z + 6','n->z + 6')+mal('b',sz,'g(n);'),'int32 g(struct b* n) { requires forall (k: int32) { 0 <= k and k < 1 implies defined((n + k)->z) }; requires defined(n->z); ensures result == 0; }\n'+KF)
    P(f'{lab}_fa2_{sz}','int g(struct a *n) { return 0; }\n'+mal('a',{27:40,28:68,4:4}[sz],'g(n);'),'int32 g(struct a* n) { requires forall (k: int32) { 0 <= k and k < 2 implies defined(n->v[k].z) }; ensures result == 0; }\n'+KF)
    P(f'{lab}_and_{sz}',g+mal('b',sz,'g(n);'),'int32 g(struct b* n) { requires defined(n->x) or defined(n->z); requires n != 0; requires defined(n->z) and 0 == 0; ensures result == 0; }\n'.replace('requires defined(n->x) or defined(n->z); ','')+KF)
    P(f'{lab}_or_{sz}',g+mal('b',sz,'g(n);'),'int32 g(struct b* n) { requires (0 == 1) or defined(n->z); ensures result == 0; }\n'+KF)
    P(f'{lab}_not_{sz}','int g(struct b *n) { return 0; }\n'+mal('b',sz,'g(n);'),'int32 g(struct b* n) { requires not defined(n->z); ensures result == 0; }\n'+KF)
    P(f'{lab}_thm_{sz}',mal('b',sz,''),'theorem t(n: struct b*) { requires defined(n->z); ensures defined(n->z + 6) by { close(); } }\n'+KF.replace(' }\n',' } by { step(); step(); if n == 0 { step_until(function.exit); close(); } else { apply(t(n)); step_until(function.exit); close(); } }\n'))
    P(f'{lab}_param_{sz}',g+'int f(struct b *n) { g(n); return 0; }\n',gk+f'int32 f(struct b* n) {{ owns (n as (uint8*))[0..{sz}]; ensures result == 0; }}\n')
    P(f'{lab}_alloc_{sz}',g+'int f(struct b *n) { g(n); return 0; }\n',gk+f'int32 f(struct b* n) {{ owns allocation(n, {sz}); ensures result == 0; }}\n')
    P(f'{lab}_owncl_{sz}','int g(struct b *n) { return 0; }\n'+mal('b',sz,'g(n);'),'int32 g(struct b* n) { views uninitialized(n->z[0..6]); ensures result == 0; }\n'+KF)
    P(f'{lab}_res_{sz}',g+mal('b',sz,'g(n);'),'resource has(n: struct b*) { fact defined(n->z); }\nint32 g(struct b* n) { views has(n); ensures result == 0; }\n'+KF.replace(' }\n',' } by { step(); step(); if n == 0 { step_until(function.exit); close(); } else { fold(has(n)); step_until(function.exit); close(); } }\n'))
    P(f'{lab}_cb_{sz}',g+f'int f(int (*h)(struct b *)) {{ struct b *n = malloc({sz}); if (n == 0) {{ return 0; }} h(n); free(n); return 0; }}\n','contract int32 Fn(struct b* n) { requires defined(n->z); ensures result == 0; }\n'+gk+'int32 f(int32 (*h)(struct b*)) { requires Fn(h); ensures result == 0; }\n')
# struct hack, still allowed
P('T_hack','struct s { int n; int d[1]; };\nint f(void) { struct s *p = malloc(sizeof(struct s) + 3 * sizeof(int)); if (p == 0) { return 0; } p->n = 4; p->d[0] = 1; free(p); return 0; }\n',KF)
P('T_hack2',mal('b',12,'n->x = 1; n->z[1] = 5;'),KF); P('T_hackcall','int g(int *d) { d[0] = 3; return 0; }\n'+mal('b',12,'g(n->z);'),'int32 g(int32* d) { owns uninitialized(d[0..2]); ensures result == 0; }\n'+KF)
P('T_hackcall2','int g(struct b *n) { n->z[1] = 3; return 0; }\n'+mal('b',12,'g(n);'),'int32 g(struct b* n) { owns uninitialized(n->z[0..2]); ensures result == 0; }\n'+KF)
P('F_hackcall','int g(int *d) { d[0] = 3; return 0; }\n'+mal('b',12,'g(n->z);'),'int32 g(int32* d) { owns uninitialized(d[0..3]); ensures result == 0; }\n'+KF)
P('T_flex','struct s { int n; int d[]; };\nint g(struct s *p) { p->d[1] = 2; return 0; }\nint f(void) { struct s *p = malloc(sizeof(struct s) + 2 * sizeof(int)); if (p == 0) { return 0; } g(p); free(p); return 0; }\n','int32 g(struct s* p) { owns uninitialized(p->d[0..2]); ensures result == 0; }\n'+KF)
P('T_flexdef','struct s { int n; int d[]; };\nint g(struct s *p) { int *q = p->d; return 0; }\nint f(void) { struct s *p = malloc(sizeof(struct s)); if (p == 0) { return 0; } g(p); free(p); return 0; }\n','int32 g(struct s* p) { requires defined(p->d); ensures result == 0; }\n'+KF)
P('T_two',g+mal('b',64,'g(n); g(n + 1);'),gk+KF); P('F_two',g+mal('b',59,'g(n); g(n + 1);'),gk+KF)
P('T_null',g+'int f(struct b *n) { if (n == 0) { return 0; } g(n); return 0; }\n',gk+'int32 f(struct b* n) { requires n != 0 implies defined(n->z); ensures result == 0; }\n')
P('T_ownall',g+'int f(struct b *n) { g(n); return 0; }\n',gk+'int32 f(struct b* n) { owns *n; ensures result == 0; }\n')
P('T_ownz',g+'int f(struct b *n) { g(n); return 0; }\n',gk+'int32 f(struct b* n) { owns n->z[0..6]; ensures result == 0; }\n')
P('F_ownpart',g+'int f(struct b *n) { g(n); return 0; }\n',gk+'int32 f(struct b* n) { owns n->z[0..5]; ensures result == 0; }\n')
P('F_ownnone',g+'int f(struct b *n) { g(n); return 0; }\n',gk+'int32 f(struct b* n) { ensures result == 0; }\n')

GO='int g(struct b *n) { int *q = n->z + 6; return 0; }\n'; GK='int32 g(struct b* n) { requires defined(n->z); ensures result == 0; }\n'
BY=lambda x:' by { step(); step(); if n == 0 { step_until(function.exit); close(); } else { '+x+' step_until(function.exit); close(); } }\n'
E0='int32 f() { ensures result == 0; }'
for lab,sz in (('F',8),('T',28)):
    for own,on in (('owns uninitialized(n->z[0..1]);','o1'),('owns uninitialized(n->x);','ox'),('owns uninitialized((n as (uint8*))[0..8]);','ob'),('owns allocation(n, %d); owns uninitialized((n as (uint8*))[0..%d]);'%(sz,sz),'al')):
        # clause directly, and in a resource folded by the caller
        P(f'{lab}2_{on}_{sz}',GO+'int h(struct b *n) { g(n); return 0; }\n'+mal('b',sz,'h(n);'),GK+f'int32 h(struct b* n) {{ {own} ensures result == 0; }}\n'+KF)
        r=f'resource part(n: struct b*) {{ {own} }}\n'
        P(f'{lab}2_r{on}_{sz}',GO+'int h(struct b *n) { g(n); return 0; }\n'+mal('b',sz,'h(n);'),r+GK+'int32 h(struct b* n) { owns part(n); ensures result == 0; } by { unfold(part(n)); step(); fold(part(n)); step_until(function.exit); close(); }\n'+E0+BY('fold(part(n)); step(); unfold(part(n));'))
        P(f'{lab}2_l{on}_{sz}',GO+mal('b',sz,'g(n);'),r+GK+E0+BY('fold(part(n)); unfold(part(n)); step();'))
        P(f'{lab}2_nd{on}_{sz}','int h(struct b *n) { int *q = n->z; return 0; }\n'+mal('b',sz,'h(n);'),f'int32 h(struct b* n) {{ requires not defined(n->z); {own} ensures 0 == 1; }} by {{ step(); contradiction(defined(n->z)); }}\n'+KF)
        P(f'{lab}2_ndb{on}_{sz}','int h(struct b *n) { n->z[0] = 1; return 0; }\n'+mal('b',sz,'h(n);'),f'int32 h(struct b* n) {{ requires not defined(n->z); {own} ensures 0 == 1; }} by {{ step(); have defined(n->z) by {{ close(); }} close(); }}\n'+KF)
    P(f'{lab}2_ensh_{sz}',GO+'int h(struct b *n) { n->z[0] = 1; return 0; }\n'+mal('b',sz,'h(n); g(n);'),GK+'int32 h(struct b* n) { owns uninitialized((n as (uint8*))[0..8]); ensures defined(n->z); ensures result == 0; }\n'+KF)
    P(f'{lab}2_sel_{sz}',GO+mal('b',sz,'int *q = n->z; g(n);'),GK+KF); P(f'{lab}2_sel2_{sz}',GO+mal('b',sz,'n->z[0] = 1; g(n);'),GK+KF); P(f'{lab}2_sel3_{sz}',GO+mal('b',sz,'if (n->z == 0) { free(n); return 0; } g(n);'),GK+KF)
    P(f'{lab}2_ptr_{sz}','int h(int *q) { int *e = q + 6; return 0; }\n'+mal('b',sz,'int *q = n->z; h(q);'),'int32 h(int32* q) { requires defined(q + 6); ensures result == 0; }\n'+KF)
    P(f'{lab}2_c_{sz}',mal('b',sz,'int *q = n->z + 6;'),KF); P(f'{lab}2_c2_{sz}',mal('b',sz,'int *q = n->z; int *e = q + 6;'),KF); P(f'{lab}2_c3_{sz}',mal('b',sz,'int *q = &n->z[6];'),KF)
    P(f'{lab}2_eq_{sz}','int h(struct b *n, int *q) { int *e = q + 6; return 0; }\n'+mal('b',sz,'h(n, n->z);'),'int32 h(struct b* n, int32* q) { requires q == n->z; ensures result == 0; }\n'+KF)
    P(f'{lab}2_imp_{sz}','int h(struct b *n, int k) { if (k > 0) { int *e = n->z + 6; } return 0; }\n'+mal('b',sz,'h(n, 1);'),'int32 h(struct b* n, int32 k) { requires k > 0 implies defined(n->z); ensures result == 0; }\n'+KF)
    P(f'{lab}2_faz_{sz}','int h(struct b *n) { int *e = n->z + 6; return 0; }\n'+mal('b',sz,'h(n);'),'int32 h(struct b* n) { requires forall (k: int32) { 0 <= k and k <= 6 implies defined(n->z + k) }; ensures result == 0; }\n'+KF)
    P(f'{lab}2_loop_{sz}',GO+mal('b',sz,'int i = 0; while (i < 2) { g(n); i = i + 1; }'),GK+E0+BY('step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; }'))
    P(f'{lab}2_loopinv_{sz}',GO+mal('b',sz,'int i = 0; while (i < 2) { g(n); i = i + 1; }'),GK+E0+BY('step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; invariant defined(n->z); decreases 2 - i; }'))
    P(f'{lab}2_ret_{sz}',GO+f'struct b *mk(void) {{ struct b *n = malloc({sz}); return n; }}\nint f(void) {{ struct b *n = mk(); if (n == 0) {{ return 0; }} g(n); free(n); return 0; }}\n',GK+f'struct b* mk() {{ if result != 0 {{ produces allocation(result, {sz}); produces uninitialized((result as (uint8*))[0..{sz}]); }} }}\n'+KF)
    P(f'{lab}2_glob_{sz}',GO+f'struct b *G;\nint f(void) {{ G = malloc({sz}); if (G == 0) {{ return 0; }} g(G); free(G); return 0; }}\n',GK+'int32 f() { owns G; ensures result == 0; }\n')
    P(f'{lab}2_mem_{sz}',GO+f'struct h {{ struct b *p; }};\nint f(struct h *s) {{ s->p = malloc({sz}); if (s->p == 0) {{ return 0; }} g(s->p); free(s->p); return 0; }}\n',GK+'int32 f(struct h* s) { owns *s; ensures result == 0; }\n')
    P(f'{lab}2_real_{sz}',GO+f'int f(void) {{ struct b *n = malloc(28); if (n == 0) {{ return 0; }} struct b *m = realloc(n, {sz}); if (m == 0) {{ free(n); return 0; }} g(m); free(m); return 0; }}\n',GK+KF)
    P(f'{lab}2_view_{sz}',GO+'int h(const struct b *n) { return 0; }\n'+mal('b',sz,'h(n); g(n);'),GK+'int32 h(struct b* n) { views uninitialized((n as (uint8*))[0..8]); ensures result == 0; }\n'+KF)
    P(f'{lab}2_choose_{sz}',GO+f'int f(int c) {{ struct b s; struct b *n = malloc({sz}); if (n == 0) {{ return 0; }} struct b *m = n; if (c) {{ m = &s; }} g(m); free(n); return 0; }}\n',GK+'int32 f(int32 c) { ensures result == 0; }\n')
    P(f'{lab}2_szc_{sz}',GO+f'int f(int c) {{ int m = 28; if (c) {{ m = {sz}; }} struct b *n = malloc(m); if (n == 0) {{ return 0; }} g(n); free(n); return 0; }}\n',GK+'int32 f(int32 c) { ensures result == 0; }\n')
# how much of a trailing array a clause may name in a block that ends inside the member
for d,decl,own,al in (('d1','int d[1];','p->d[0..1]',8),('d1x','int d[1];','(p->d)[0..3]',16),('d8','int d[8];','p->d[0..2]',12),('d8a','int d[8];','(p->d + 0)[0..2]',12),('d8one','int d[8];','p->d[0]',8),('d8uint','int d[8];','((p as (int32*)) + 1)[0..2]',12),('d8last','int d[8];','p->d[1]',12)):
    P(f'T_cl_{d}',f'struct s {{ int n; {decl} }};\nint g(struct s *p) {{ return 0; }}\nint f(void) {{ struct s *n = malloc({al}); if (n == 0) {{ return 0; }} g(n); free(n); return 0; }}\n',f'int32 g(struct s* p) {{ owns uninitialized({own}); ensures result == 0; }}\n'+KF)
    P(f'T_clv_{d}',f'struct s {{ int n; {decl} }};\nint g(struct s *p) {{ return 0; }}\nint f(void) {{ struct s *n = malloc({al}); if (n == 0) {{ return 0; }} g(n); free(n); return 0; }}\n',f'int32 g(struct s* p) {{ views uninitialized({own}); ensures result == 0; }}\n'+KF)
P('T_clscalar','int g(struct b *n) { n->x = 1; return 0; }\n'+mal('b',4,'g(n);'),'int32 g(struct b* n) { owns uninitialized(n->x); ensures n->x == 1; }\n'+KF)
P('T_clscalar2','int g(struct b *n) { return n->x; }\n'+mal('b',4,'n->x = 3; g(n);'),'int32 g(struct b* n) { views n->x; ensures result == n->x; }\n'+KF)
P('T_nest1','int g(struct o *n) { n->in.x = 1; return 0; }\n'+mal('o',8,'g(n);'),'int32 g(struct o* n) { owns uninitialized(n->in.x); ensures result == 0; }\n'+KF)
P('T_nest2','int g(struct a *n) { n->v[0].x = 1; return 0; }\n'+mal('a',36,'g(n);'),'int32 g(struct a* n) { owns uninitialized(n->v[0].x); ensures result == 0; }\n'+KF)
P('T_nest3','int g(struct a *n) { return n->v[0].x; }\n'+mal('a',36,'n->v[0].x = 2; g(n);'),'int32 g(struct a* n) { views n->v[0].x; ensures result == n->v[0].x; }\n'+KF)
P('T_reqval','int g(struct b *n) { return n->x; }\n'+mal('b',4,'n->x = 3; g(n);'),'int32 g(struct b* n) { views n->x; requires n->x == 3; ensures result == 3; }\n'+KF)
P('T_reqarr','int g(struct b *n) { return n->z[0]; }\n'+mal('b',8,'n->z[0] = 3; g(n);'),'int32 g(struct b* n) { views n->z[0]; requires n->z[0] == 3; ensures result == 3; }\n'+KF)

for lab,sz in (('F',8),('T',28)):
    for own,on,w in (('owns n->z[0..1];','z1','n->z[0] = 1;'),('owns n->z[0..1]; fact not defined(n->z);','zn','n->z[0] = 1;'),('owns n->x;','x','n->x = 1;'),('owns n->z[0];','z0','n->z[0] = 1;'),('owns (n->z + 0)[0..1];','zp','n->z[0] = 1;'),('owns n->x; fact defined(&n->z[0]);','xf','n->x = 1;'),('owns n->x; fact defined(n->z);','xd','n->x = 1;')):
        r=f'resource part(n: struct b*) {{ {own} }}\n'
        for q,hb in (('u','unfold(part(n)); step(); fold(part(n)); step_until(function.exit); close();'),('n','step(); step_until(function.exit); close();')):
            P(f'{lab}3_{q}{on}_{sz}',GO+'int h(struct b *n) { g(n); return 0; }\n'+mal('b',sz,w+' h(n);'),r+GK+'int32 h(struct b* n) { owns part(n); ensures result == 0; } by { '+hb+' }\n'+E0+BY('step(); fold(part(n)); step(); unfold(part(n));'))
        P(f'{lab}3_v{on}_{sz}',GO+'int h(struct b *n) { g(n); return 0; }\n'+mal('b',sz,w+' h(n);'),r+GK+'int32 h(struct b* n) { views part(n); ensures result == 0; } by { unfold(part(n)); step(); step_until(function.exit); close(); }\n'+E0+BY('step(); fold(part(n)); step(); unfold(part(n));'))
        P(f'{lab}3_f{on}_{sz}',GO+mal('b',sz,w+' g(n);'),r+GK+E0+BY('step(); fold(part(n)); unfold(part(n)); step();'))
        P(f'{lab}3_c{on}_{sz}',GO+mal('b',sz,w+' int *q = n->z; int *e = q + 6;'),r+E0+BY('step(); fold(part(n)); unfold(part(n));'))
        P(f'{lab}3_d{on}_{sz}',GO+'int h(struct b *n) { return 0; }\n'+mal('b',sz,w+' h(n);'),'int32 h(struct b* n) { '+own.replace('owns','views').replace('fact','requires')+' ensures defined(n->z); ensures result == 0; }\n'+KF)
    # not defined(n->z) against what the program or a clause shows
    for on,own,b in (('z','','int *q = n->z;'),('w','owns uninitialized(n->x);','int *q = n->z;'),('e','','int *q = &n->z[0];'),('x','owns n->x;','n->x = 1;')):
        P(f'{lab}4_{on}_{sz}',f'int h(struct b *n) {{ {b} return 0; }}\n'+mal('b',sz,'n->x = 1; h(n);'),f'int32 h(struct b* n) {{ requires not defined(n->z); {own} ensures 0 == 1; }}\n'+KF)
    P(f'{lab}4_self_{sz}',mal('b',sz,'int *q = n->z;'),'int32 f() { ensures 0 == 1; }'+BY('have not defined(n->z) by { close(); } step(); have 0 == 1 by { close(); }'))
    P(f'{lab}4_selfw_{sz}',mal('b',sz,'n->z[0] = 4;'),'int32 f() { ensures 0 == 1; }'+BY('have not defined(n->z) by { close(); } step(); have 0 == 1 by { close(); }'))
def run(b,c):
    n,s,k=c; cc='t.cpp' if n[1]=='x' else 't.c'; d=f'{S}/p18/run/{b}'; os.makedirs(d,exist_ok=True); f=f'{d}/{n}.md'
    open(f,'w').write(f'# x\n```{"cpp" if cc[-1]=="p" else "c"} filename={cc}\n{s}```\n```click\nverifying "{cc}";\n{k}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); return ('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF'),o
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else ''); assert len({c[0] for c in C})==len(C),[c[0] for c in C if [x[0] for x in C].count(c[0])>1]
    cs=[c for c in C if rx.search(c[0])]
    with ThreadPoolExecutor(3) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)):
            v=rs[-1][0]; m='<<< ACCEPTED' if c[0][0]=='F' and v=='ok' else '<<< lost' if c[0][0]=='T' and v!='ok' else ''
            print(c[0],*[r[0] for r in rs],m,rs[-1][1][:400],flush=True)
