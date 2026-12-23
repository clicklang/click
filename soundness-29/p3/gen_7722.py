exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import itertools
# every callee is verified with an honest contract; f claims stale (F) or true (T) value of x
D='''struct o { int *q; int v; }; struct n { struct n *nx; int *q; };
union u { int *q; long l; };
int *G;
void ext(int **a, int v) { **a = v; }
void sto(struct o *s, int *p) { s->q = p; }
void stg(int *p) { G = p; }
void wrg(int v) { *G = v; }
void wro(struct o *s, int v) { *s->q = v; }
int *idp(int *p) { return p; }
int *ldo(struct o *s) { return s->q; }
void wrv(struct o *s, int v) { s->v = v; }
void wri(int *p, int v) { *p = v; }
void nop(int *p) { }
void wrc(void *c, int v) { *(((struct o *)c)->q) = v; }
void wru(union u *w, int v) { *w->q = v; }
'''
C='''void ext(int32** a, int32 v) { views *a; owns **a; ensures **a == v; ensures *a == old(*a); }
void sto(struct o* s, int32* p) { owns s->q; ensures s->q == p; }
void stg(int32* p) { owns p.c::G; ensures p.c::G == p; }
void wrg(int32 v) { views p.c::G; owns *p.c::G; ensures *p.c::G == v; }
void wro(struct o* s, int32 v) { views s->q; owns *s->q; ensures *s->q == v; }
int32* idp(int32* p) { ensures result == p; }
int32* ldo(struct o* s) { views s->q; ensures result == s->q; }
void wrv(struct o* s, int32 v) { owns s->v; ensures s->v == v; }
void wri(int32* p, int32 v) { owns *p; ensures *p == v; }
void nop(int32* p) { owns *p; ensures 1 == 1; }
'''
use={'ext':'void ext','sto':'void sto','stg':'void stg','wrg':'void wrg','wro':'void wro','idp':'int32* idp','ldo':'int32* ldo','wrv':'void wrv','wri':'void wri','nop':'void nop'}
def c(name,body,t,f,g=False,extra='',xd=''):
    import re
    specs=''.join(l+'\n' for l in C.splitlines() if re.search(r'\b%s\('%re.search(r'(\w+)\(',l).group(1),body)).replace('p.c::G','G')
    for k,v in (('T',t),('F',f)):
        cfd('7722a',k+'_'+name,D+xd+'int f(void) { %s }\n'%body,specs+extra+'int32 f() { %sensures result == %d; }\n'%('owns G; ' if g else '',v))
P='int x = 1; int y = 2; struct o s; s.v = 0; s.q = 0; '
c('cell',P+'s.q = &x; wro(&s, 5); return x;',5,1)
c('cellsto',P+'sto(&s, &x); wro(&s, 5); return x;',5,1)
c('cellsto2',P+'sto(&s, &y); sto(&s, &x); wro(&s, 5); return x + y;',7,3)
c('cellld',P+'sto(&s, &x); int *p = ldo(&s); *p = 5; return x;',5,1)
c('cellld2',P+'sto(&s, &x); int *p = ldo(&s); wri(p, 5); return x;',5,1)
c('celldir',P+'sto(&s, &x); *s.q = 5; return x;',5,1)
c('cellv',P+'sto(&s, &x); wrv(&s, 3); wro(&s, 5); return x;',5,1)
c('selfown',P+'sto(&s, &s.v); wro(&s, 5); return s.v;',5,0)
c('selfv',P+'sto(&s, &s.v); *s.q = 5; return s.v;',5,0)
c('selfld',P+'sto(&s, &s.v); int *p = ldo(&s); wri(p, 5); return s.v;',5,0)
c('ret',P+'int *p = idp(&x); *p = 5; return x;',5,1)
c('retc',P+'int *p = idp(&x); wri(p, 5); return x;',5,1)
c('ret2',P+'int *p = idp(idp(&x)); wri(p, 5); return x + y;',7,3)
c('glob',P+'stg(&x); wrg(5); return x;',5,1,True)
c('globd',P+'stg(&x); *G = 5; return x;',5,1,True)
c('globl',P+'stg(&x); int *p = G; wri(p, 5); return x;',5,1,True)
c('loop',P+'sto(&s, &x); for (int i = 0; i < 2; i++) { wro(&s, 5 + i); } return x;',6,1)
c('loopd',P+'sto(&s, &x); for (int i = 0; i < 2; i++) { *s.q = 5 + i; } return x;',6,1)
c('loopsw',P+'sto(&s, &x); for (int i = 0; i < 2; i++) { wro(&s, 5); sto(&s, &y); } return x * 10 + y;',55,12)
c('br',P+'if (y == 2) sto(&s, &x); else sto(&s, &y); wro(&s, 5); return x;',5,1)
c('ptrpp',P+'int *p = &y; int **a = &p; *a = &x; ext(&p, 5); return x + y;',7,3)
c('ptrpp2',P+'int *p = &y; int **a = &p; *a = &x; **a = 5; return x;',5,1)
c('two','int x = 1; int y = 2; struct o s; struct o t; s.v = 0; t.v = 0; s.q = 0; t.q = 0; sto(&s, &x); sto(&t, &y); wro(&t, 5); wro(&s, 6); return x * 10 + y;',65,12)
c('cpy','int x = 1; struct o s; struct o t; s.v = 0; s.q = 0; sto(&s, &x); t = s; wro(&t, 5); return x;',5,1)
c('un','int x = 1; union u w; w.q = &x; *w.q = 5; return x;',5,1)
c('cast',P+'sto(&s, &x); void *c = &s; *((struct o *)c)->q = 5; return x;',5,1)
c('arr','int x = 1; int y = 2; int *a[2]; a[0] = &y; a[1] = &x; ext(&a[1], 5); return x + y;',7,3)
c('arr2','int a[2]; a[0] = 1; a[1] = 2; struct o s; s.v = 0; s.q = 0; s.q = 0; sto(&s, &a[1]); wro(&s, 5); return a[0] * 10 + a[1];',15,12)
c('keep',P+'sto(&s, &x); wri(&y, 9); return x;',1,9)
c('keepo',P+'sto(&s, &y); wro(&s, 9); return x;',1,9)
c('pv',P+'int *p = &x; struct o *z = &s; z->q = p; z->v = 4; wro(z, 5); return *p + s.v;',9,5)
c('ppx','int x = 1; int *p = &x; int **pp = &p; nop(&x); ext(pp, 5); return x;',5,1)
c('ptrlocal','int x = 1; int y = 2; int *p = &y; int **pp = &p; *pp = &x; *p = 5; return x;',5,1)
# resource body holding pointer
R='resource obj(s: struct o*) { let _ = 0; owns s->q; owns *s->q; owns s->v; }\n'
R='resource obj(s: struct o*) { owns s->q; owns *s->q; owns s->v; }\n'
RC='void upd(struct o *s, int v) { *s->q = v; }\nvoid updv(struct o *s, int v) { s->v = v; }\n'
RS=R+'void upd(struct o* s, int32 v) { owns obj(s); ensures *s->q == v; }\nvoid updv(struct o* s, int32 v) { owns obj(s); ensures s->v == v; ensures *s->q == old(*s->q); }\n'
c('res',P+'sto(&s, &x); upd(&s, 5); return x;',5,1,extra=RS,xd=RC)
c('resd',P+'s.q = &x; upd(&s, 5); return x;',5,1,extra=RS,xd=RC)
c('resv',P+'sto(&s, &x); updv(&s, 5); return x * 10 + s.v;',15,10,extra=RS,xd=RC)
H='resource hid(s: struct o*) { owns s->q; owns *s->q; }\n'
HS=H+'void upd(struct o* s, int32 v) { owns hid(s); ensures 1 == 1; }\n'
c('hid',P+'sto(&s, &x); upd(&s, 5); return x;',5,1,extra=HS,xd='void upd(struct o *s, int v) { *s->q = v; }\n')
c('hidl',P+'sto(&s, &x); for (int i = 0; i < 2; i++) upd(&s, 5); return x;',5,1,extra=HS,xd='void upd(struct o *s, int v) { *s->q = v; }\n')
c('hidy',P+'sto(&s, &x); upd(&s, 5); return y;',2,1,extra=HS,xd='void upd(struct o *s, int v) { *s->q = v; }\n')
# list resource
LR='resource lst(p: struct n*) { if p != 0 { owns p->nx; owns p->q; owns *p->q; owns lst(p->nx); } }\n'
LS=LR+'void updl(struct n* p, int32 v) { owns lst(p); ensures 1 == 1; }\n'
LC='void updl(struct n *p, int v) { if (p) { *p->q = v; } }\n'
c('lst','int x = 1; int y = 2; struct n a; struct n b; a.nx = &b; a.q = &y; b.nx = 0; b.q = &x; updl(&a, 5); return x;',1,5,extra=LS,xd=LC)
c('lst1','int x = 1; struct n a; a.nx = 0; a.q = &x; updl(&a, 5); return x;',5,1,extra=LS,xd=LC)
