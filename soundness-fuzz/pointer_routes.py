# Every row: x is 2 (set by a call or directly), something writes 5 through a pointer the callee got another way. True 5, false 2/7.
import subprocess,sys,os
W=f'krun{os.getpid()}'; os.makedirs(W,exist_ok=True)
H='''struct bx { int *p; int v; };
int *gp; struct bx gb; struct bx *gd;
void s2(int *a); void s7(int *a); void s5(int *a); void any(void);
struct bx *mk(int *p); struct bx *nw(void); struct bx *wrap(int *p); void unwrap(struct bx *d); void wo(struct bx *d); void w5(struct bx *d); void wl(struct bx *d); void ws(struct bx *d);
void wg(void); void wgb(void); void wgd(void); void sg(int *p); void tk(int *p); int *bk(void); void setp(int **a, int *p); void w2(int *a, struct bx *d); void ww(int **pp);
static void i5(struct bx *d) { *(d->p) = 5; } static void iv(struct bx *d) { d->v = 5; } static void ig(void) { *gp = 5; }
'''
E='''resource box(d: struct bx*) { owns *d; owns *(d->p); }
resource boxv(d: struct bx*, k: int32) { owns *d; owns *(d->p); fact *(d->p) == k; }
resource held(p: int32*) { owns *p; }
extern void s2(int *a) { owns *a; ensures *a == 2; }
extern void s7(int *a) { owns *a; ensures *a == 7; }
extern void s5(int *a) { owns *a; ensures *a == 5; }
extern void any() { ensures 0 == 0; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern struct bx *nw() { produces *result; ensures aligned(result, 8); }
extern void setp(int **a, int *p) { owns *a; ensures *a == p; }
extern struct bx *wrap(int *p) { consumes *p; produces box(result); ensures aligned(result, 8); ensures result->p == p; }
extern void unwrap(struct bx *d) { consumes box(d); produces *d; produces *(d->p); ensures d->p == old(d->p); ensures *(d->p) == old(*(d->p)); }
extern void wo(struct bx *d) { owns *d; owns *(d->p); ensures d->p == old(d->p); ensures *(d->p) == 5; }
extern void w5(struct bx *d) { views d->p; owns *(d->p); ensures *(d->p) == 5; }
extern void wl(struct bx *d) { owns box(d); ensures d->p == old(d->p); ensures *(d->p) == 5; }
extern void ws(struct bx *d) { owns d->v; ensures d->v == 5; }
extern void wg() { views gp; owns *gp; ensures *gp == 5; }
extern void wgb() { views gb.p; owns *(gb.p); ensures *(gb.p) == 5; }
extern void sg(int *p) { owns gp; ensures gp == p; }
extern void ww(int **pp) { views *pp; owns **pp; ensures **pp == 5; }
extern void w2(int *a, struct bx *d) { owns *a; owns *(d->p); views d->p; ensures *(d->p) == 5; ensures *a == 9; }
'''
S={ # name:(statements, clauses, proof or None)
'own cell wo':('struct bx *d = mk(&x); wo(d);',''),'own cell w5':('struct bx *d = mk(&x); w5(d);',''),'own cell store':('struct bx *d = mk(&x); *(d->p) = 5;',''),'own cell inl':('struct bx *d = mk(&x); i5(d);',''),
'store v then w5':('struct bx *d = mk(&x); d->v = 1; w5(d);',''),'w5 then store v':('struct bx *d = mk(&x); w5(d); d->v = 1;',''),'store v, any, w5':('struct bx *d = mk(&x); d->v = 1; any(); w5(d);',''),'store p':('struct bx *d = nw(); d->p = &x; w5(d);',''),'store p store v':('struct bx *d = nw(); d->p = &x; d->v = 3; *(d->p) = 5;',''),
'store p2':('struct bx *d = nw(); d->p = &x; struct bx *e = nw(); e->p = d->p; w5(e);',''),'nested':('struct bx *d = mk(&x); struct bx *e = mk(d->p); s7(e->p); e->v = 1; w5(d);',''),
'local struct':('struct bx b; b.p = &x; b.v = 1; w5(&b);',''),'local struct mk':('struct bx *d = mk(&x); struct bx b; b.p = d->p; b.v = 1; w5(&b);',''),'copy':('struct bx *d = mk(&x); struct bx b = *d; w5(&b);',''),
'wrap wl':('struct bx *d = wrap(&x); wl(d); unwrap(d);',''),'wrap unwrap s5':('struct bx *d = wrap(&x); unwrap(d); s5(d->p);',''),'wrap unwrap store':('struct bx *d = wrap(&x); unwrap(d); *(d->p) = 5;',''),'wrap unwrap v s5':('struct bx *d = wrap(&x); unwrap(d); d->v = 1; s5(d->p);',''),'wrap unwrap s5 v':('struct bx *d = wrap(&x); unwrap(d); s5(d->p); d->v = 1;',''),
'global':('gp = &x; wg();','owns gp;'),'global sg':('sg(&x); wg();','owns gp;'),'global sg any':('sg(&x); any(); wg();','owns gp;'),'global inl':('sg(&x); ig();','owns gp;'),'global store':('sg(&x); *gp = 5;','owns gp;'),'global sg nw':('sg(&x); struct bx *d = nw(); d->v = 1; wg();','owns gp;'),'global wg nw':('sg(&x); wg(); struct bx *d = nw(); d->v = 1;','owns gp;'),'global gb':('gb.p = &x; wgb();','owns gb;'),'global gb v':('gb.p = &x; gb.v = 1; wgb(); gb.v = 2;','owns gb;'),
'pp':('int *q = 0; setp(&q, &x); ww(&q);',''),'pp mk':('struct bx *d = mk(&x); ww(&d->p);',''),'two args':('int y = 1; struct bx *d = mk(&x); w2(&y, d);',''),'two args v':('int y = 1; struct bx *d = mk(&x); w2(&d->v, d);',''),
'v is x':('struct bx *d = mk(&x); d->v = 1; *(d->p) = d->v + 4;',''),'param':('*o = &x; ww(o);','owns *o;'),'param v':('*o = &x; struct bx *d = nw(); d->v = 1; ww(o);','owns *o;'),
'loop':('struct bx *d = mk(&x); for (int i = 0; i < 2; i++) { d->v = i; w5(d); }',''),'if':('struct bx *d = mk(&x); if (n) { d->v = 1; } else { d->v = 2; } w5(d);',''),'if2':('struct bx *d = mk(&x); if (n) { w5(d); } else { *(d->p) = 5; } d->v = 3;',''),
'cond ptr':('int y = 1; int *q = 0; setp(&q, n ? &x : &y); if (n) { s5(q); } else { x = 5; }',''),'reassign':('struct bx *d = mk(&x); d = mk(&x); d->v = 1; w5(d);',''),
}
FOLD={'res fold':('struct bx *d = mk(&x); wl(d); ',''),}
def go(b,body,cl,k,pf=''):
    open(W+'/k.c','w').write(H+f'int f(int n, int **o) {{ {body} return x; }}'); open(W+'/k.click','w').write('verifying "k.c";\n'+E+f'int f(int n, int **o) {{ {cl} ensures result == {k}; }}{pf}\n')
    try: q=subprocess.run([os.path.abspath(b),'verify','k.click'],capture_output=True,text=True,timeout=120,cwd=W)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,' '.join((q.stdout+q.stderr).split())
if __name__=='__main__':
  for pn,P in (('direct','int x = 2; '),('call','int x = 0; s2(&x); '),('call7','int x = 0; s2(&x); s7(&x); ')):
    print('==',pn)
    for l,(s,cl) in S.items():
        o=[]
        for b in sys.argv[1:]:
            t=go(b,P+s,cl,5); r=[t[0]]+[go(b,P+s,cl,k)[0] for k in (2,7,0)]; o.append(('HIT ' if 0 in r[1:] else '')+str(r))
        print(f'{l:18}',o,t[1][:110] if t[0] else '',flush=True)
