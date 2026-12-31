import os,sys,subprocess
from concurrent.futures import ThreadPoolExecutor as Pool
N=[]
def put(n,c,k):
    d='everyday/'+n; os.makedirs(d,exist_ok=True); open(d+'/t.c','w').write(c); open(d+'/t.click','w').write(k); N.append(n)
PRE='#include <stdlib.h>\nstruct o { int *p; int *r; int *t; int k; };\nstruct nd { struct nd *up; struct nd *next; int v; };\nvoid del(struct o *b);\nvoid use(int *z);\nvoid idle(struct o *b);\nint *id(int *z);\n'
def w(n,L,res,sig,csig,body,cons,pf='',ext=''):
    k=f'''{res}
extern void del(struct o* b) {{ consumes h: held(b); produces *b; {ext}}}
extern void use(int32* z) {{ owns z[0..1]; }}
extern void idle(struct o* b) {{ owns *b; ensures b->p == old(b->p); ensures b->r == old(b->r); ensures b->t == old(b->t); }}
extern int32* id(int32* z) {{ ensures result == z; }}
'''
    put(n,f'{PRE}int f({sig}) {{ {body} }}\n',f'verifying "t.c";\n{k}int32 f({csig}) {{ {cons} ensures 0 == 0; }}{pf}\n')
U={'cmp':'int u = {x} == 0;','cmp2':'int u = {x} == {x};','step':'int *s = {x} + 1;','pass':'(void)id({x});','conv':'unsigned long c = (unsigned long){x};','read':'int v = {x}[0];','use':'use({x});'}
ST={'none':'','estore':'e->k = 1; ','wstore':'w[0] = 3; ','call':'idle(e); ','two':'e->k = 1; w[0] = 4; '}
sig='struct o *b, struct o *e, int *w, int *y'; cs='struct o* b, struct o* e, int32* w, int32* y'
B='field q: int32*; owns *o; owns *(o->p); owns allocation(o->p, 4); fact o->p != 0; '
RES={
'plus1':'fact o->p + 1 == q; ',
'plus1r':'fact o->p + 1 == o->r; ',
'rq':'fact o->r == q; ',
'rq_t':'fact o->r == q; fact o->t == o->p; ',
'neigh':'fact o->r + 1 == o->p; ',
'neigh2':'fact o->r + 1 == o->p; fact o->t == o->p + 1; ',
'orr':'fact o->r == o->p or o->r == q; ',
'imp':'fact o->k == 0 implies o->r == o->p; ',
'ne':'fact o->r != o->p; fact o->t != q; fact o->r == q; ',
'null':'fact o->r == 0; fact o->t == 0; fact q == 0; ',
}
H='consumes h: held(b); owns *e; owns w[0..1]; owns y[0..1]; produces *b; '
for rn,rf in RES.items():
  res='resource held(o: struct o*) { '+B+rf+'}'
  ties={'plus1':['h.q == w'],'plus1r':['b->r == w'],'rq':['h.q == w','b->r == w'],'rq_t':['h.q == w','b->r == w'],'neigh':['b->r == w'],'neigh2':['b->r == w','b->t == y'],'orr':['h.q == w'],'imp':['b->r == w','b->r == w and b->k == 1'],'ne':['h.q == w','b->r == w'],'null':['b->p != w']}[rn]
  for ti,tie in enumerate(ties):
   for sn,st in ST.items():
    for un,u in U.items():
      w(f'{rn}{ti}-{sn}-kept-{un}','T',res,sig,cs,f'{st}del(b); {u.format(x="w")} return 0;',H+f'requires {tie}; ')
      w(f'{rn}{ti}-{sn}-kepty-{un}','T',res,sig,cs,f'{st}del(b); {u.format(x="y")} return 0;',H+f'requires {tie}; ')
      if un in('cmp','cmp2','step','pass','conv') and rn!='null' and not(un=='step' and rn=='plus1'):
        w(f'{rn}{ti}-{sn}-savedr-{un}','T',res,sig,cs,f'int *x = b->r; {st}del(b); {u.format(x="x")} return 0;',H+f'requires {tie}; '+('requires b->r == w; ' if rn!='plus1' else ''))
for rn in RES:
  res='resource held(o: struct o*) { '+B+RES[rn]+'}'
  for tn,tie in (('qp','h.q == e->p'),('rp','b->r == e->p'),('both','h.q == e->p; requires g.q == b->p'),('rr','b->r == e->r'),('adj','b->p + 1 == e->p')):
    if rn=='null' and tn!='adj': continue
    if tn=='both' and rn=='plus1': continue
    for sn,st in (('none',''),('wstore','w[0] = 3; ')):
     for un in('cmp','step','pass','conv'):
      u=U[un]; H2='consumes h: held(b); owns g: held(e); owns w[0..1]; owns y[0..1]; produces *b; '+f'requires {tie}; '
      n=2 if st else 1
      w(f'two{rn}-{tn}{sn}-kept-{un}','T',res,sig,cs,f'int *x = e->p; {st}del(b); {u.format(x="x")} return 0;',H2,' by { '+f'step_until(statement({n}).entry); '+'step(del, { h: h }); step_until(function.exit); close(); }')
HK='target "x86_64-unknown-linux-gnu";\nruntime "modeled-pthread";\nverifying "t.c" as s;\n'
P='#include <pthread.h>\n#include <stdlib.h>\n#include <string.h>\nstruct h { pthread_mutex_t mu; int k; };\nstruct h *same(struct h *q);\n'
KS='extern struct h* same(struct h* q) { ensures result == q; }\n'
def m(n,c,k): put(n,f'{P}{c}\n',f'{HK}{KS}{k}\n')
I='pthread_mutex_init(&r->mu, 0); '; D='pthread_mutex_destroy(&r->mu); '; LU='pthread_mutex_lock(&r->mu); pthread_mutex_unlock(&r->mu); '
E='ensures result == 0; }'; F='int32 f(struct h* p) { owns *p; requires aligned(p, 8); '+E
for eq,q in (('dir','%s'),('same','same(%s)')):
    G=q%'(struct h *)&g'; R='struct h *r = '+q%'p'+'; '
    m(f'{eq}-ok','int f(struct h *p) { '+R+I+D+'return 0; }',F)
    m(f'{eq}-oklu','int f(struct h *p) { '+R+I+LU+D+'return 0; }',F)
    m(f'{eq}-ok2','int f(struct h *p) { '+R+'pthread_mutex_init(&p->mu, 0); '+D+'return 0; }',F)
    m(f'{eq}-glob-main',f'struct h g;\nint main(void) {{ struct h *r = {G}; {I}{D}return 0; }}','int32 main() { '+E)
    m(f'{eq}-loc',f'int f(void) {{ struct h g; struct h *r = {G}; {I}{D}return 0; }}','int32 f() { '+E)
    m(f'{eq}-heap','int f(void) { struct h *p = malloc(sizeof(struct h)); if (p == 0) { return 0; } '+R+I+D+'free(p); return 0; }','int32 f() { '+E)
    m(f'{eq}-k','int f(struct h *p) { '+R+I+'p->k = 3; '+D+'return r->k - 3; }',F)
def ok(b,n): return subprocess.run([b,'verify',f'everyday/{n}/t.click'],capture_output=True,timeout=120).returncode==0
print(len(N));sys.exit()
for n,r in zip(N,R):
    if r[0] and not r[-1]: print('LOST',n)
print(len(N),'programs; accepted:',*[sum(x) for x in zip(*R)])