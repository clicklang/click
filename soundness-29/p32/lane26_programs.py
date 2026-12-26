import os
C='#include <stdlib.h>\nstruct box { int *p; int v; };\n%s\nint f(struct box *b, int **a, int *p, int *r, int *s) { %s(r); %s }\n'
K='%sverifying "t.c";\n%s\nint32 f(struct box* b, int32** a, int32* p, int32* r, int32* s) { %s%s%s ensures %s; }\n'
R='consumes r[0..1]; consumes allocation(r, 4);'; P='p[0..1]; %s allocation(p, 4); '
HB='resource hb(x: int32*) { owns x[0..1]; owns allocation(x, 4); }\n'
CALLEE={'drop':('void drop(int *x);','extern void drop(int32* x) { consumes x[0..1]; consumes allocation(x, 4); }',R),
 'dropd':('void dropd(int *x) { free(x); }','void dropd(int32* x) { consumes x[0..1]; consumes allocation(x, 4); }',R),
 'drophb':('void drophb(int *x);','extern void drophb(int32* x) { consumes hb(x); }','consumes hb(r);')}
KEEP={'own':'owns '+P%'owns','view':'views p[0..1]; ','two':'owns '+P%'owns'+'owns s[0..1]; owns allocation(s, 4); ','none':'','cons':'consumes '+P%'consumes'}
CELL={'cell':('b->p','views b->p; requires b->p == r; '),'cell2':('b->p','views b->p; views b->v; requires b->p == r; '),'arr':('a[1]','views a[0..2]; requires a[1] == r; '),
 'via s':('b->p','views b->p; requires b->p == s; requires s == r; '),'own cell':('b->p','owns b->p; owns b->v; requires b->p == r; ')}
W='int *q = malloc(4); if (q == 0) return 7; int *t = {e}; if ({e} == q) t = q; *q = 1; if ({e} == q) *t = 7; else *q = 7; int x = *q; free(q); return x;'
n=0
for cn,(pr,ct,res) in CALLEE.items():
  for kn,ks in KEEP.items():
    if cn=='drophb' and kn=='view': continue
    for an,(e,sp) in CELL.items():
      if (an=='own cell')!=(cn=='drophb'): continue
      if an=='via s' and kn=='two': ks=ks.replace('s[0..1]','w[0..1]').replace('allocation(s','allocation(w')
      for u in ('== 0','== p','wit'):
        if u=='== p' and kn in('none','cons') or u=='wit' and an!='cell2': continue
        tail=W.format(e=e) if u=='wit' else f'return {e} {u};'
        c=C%(pr,cn,('free(p); ' if kn=='cons' else '')+tail); k=K%(HB if cn=='drophb' else '',ct,sp,ks,res,'result == 7' if u=='wit' else '0 == 0')
        if 'w[0..1]' in k: c=c.replace('int *s)','int *s, int *w)'); k=k.replace('int32* s)','int32* s, int32* w)')
        n+=1; d=f'p{n:02}'; os.makedirs(d,exist_ok=True); open(d+'/t.c','w').write(c); open(d+'/t.click','w').write(k); print(d,cn,kn,an,u,sep=' / ')
