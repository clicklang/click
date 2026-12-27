import os
K='''verifying "a.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* p) { consumes p[0..1]; consumes allocation(p, 4); requires p != 0; }
int32 f(KPAR) {
    HEAD
    ensures result == 0 or result == 1;
} by {
LOOP    step_until(function.exit);
    close();
}
'''
L2='''    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        invariant u == 0 or u == 1;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant u == 0 or u == 1;
                invariant 0 <= j and j <= 1;
                decreases 1 - j;
            }
        }
    }
'''
L1='''    step_until(loop(0).entry);
    loop {
        invariant 0 <= j and j <= 1;
        decreases 1 - j;
    }
'''
t=open('truth','w')
# decl, writer, reader
V={'hh':('int *x = 0; int **h = &x;','*h','*h'),'xh':('int *x = 0; int **h = &x;','x','*h'),'hx':('int *x = 0; int **h = &x;','*h','x'),'xx':('int *x = 0; int **h = &x;','x','x'),
 'plain':('int *x = 0;','x','x'),
 'sv':('struct b s; s.p = 0;','s.p','s.p'),'sh':('struct b s; s.p = 0; struct b *h = &s;','h->p','h->p'),
 'arr':('int *t[2]; t[0] = 0; int **h = t;','h[0]','h[0]'),
 'par':('','*h','*h'),'hhd':('int *x = 0; int *d = 0; int **h = &x;','*h','*h')}
for v,(d,w,r) in V.items():
  for fr in ('free','drop'):
    for u in ('next','after','one','oneline','direct'):
        for g in (0,1):
            e=f' {w} = 0;' if g else ''
            inn=f'int j = 0; while (j < 1) {{ {fr}(m); j = j + 1; }}'
            body={'next':f'while (i < 3) {{ u = {r} == 0; int *m = make(); {w} = m; {inn}{e} i = i + 1; }}',
             'after':f'while (i < 3) {{ int *m = make(); {w} = m; {inn}{e} i = i + 1; }} u = {r} == 0;',
             'one':f'int *m = make(); {w} = m; {inn}{e} u = {r} == 0;',
             'oneline':f'int *m = make(); {w} = m; {inn} int *q = m; {e} u = {r} == 0;' ,
             'direct':f'while (i < 3) {{ int *m = make(); {w} = m; {fr}(m);{e} i = i + 1; }} u = {r} == 0;'}[u]
            if u=='oneline': continue
            n=f'{v}_{fr}_{u}_{g}'; os.makedirs(n,exist_ok=True)
            P='int **h' if v=='par' else 'void'
            open(n+'/a.c','w').write(f'#include <stdlib.h>\nstruct b {{ int *p; }};\nint *make(void);\nvoid drop(int *p);\nint f({P}) {{\n    {d}\n    int u = 0;\n    int i = 0;\n    {body}\n    return u;\n}}\n')
            L={'one':L1,'direct':L2.split('        maintain')[0]+'    }\n'}.get(u,L2)
            open(n+'/a.click','w').write(K.replace('KPAR','int32** h' if v=='par' else '').replace('HEAD','owns h[0..1];' if v=='par' else '').replace('LOOP',L))
            t.write(f'{n} {g} {v} {fr} {u}\n')
