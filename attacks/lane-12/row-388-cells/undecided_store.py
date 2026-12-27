import os
H='''#include <stdlib.h>
int *make(void);
int f(PAR int n) {
    int u = 0;
    int i = 0;
BODY
    return u;
}
'''
K='''verifying "a.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
int32 f(KPAR int32 n) {
    HEAD
    ensures result == 0 or result == 1;
} by {
LOOP    step_until(function.exit);
    close();
}
'''
L='''    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        invariant u == 0 or u == 1;
        decreases 3 - i;
    }
'''
W=lambda s:'    while (i < 3) {\n        '+s+'\n        i = i + 1;\n    }'
sh={
 'idx':('int **a, int k,','int32** a, int32 k,','owns a[0..2]; requires 0 <= k and k < 2;','a[k]','a[1 - k]'),
 'two':('int **a, int j, int k,','int32** a, int32 j, int32 k,','owns a[0..2]; requires 0 <= k and k < 2; requires 0 <= j and j < 2; requires j != k;','a[k]','a[j]'),
 'eqk':('int **a, int j, int k,','int32** a, int32 j, int32 k,','owns a[0..2]; requires 0 <= k and k < 2; requires 0 <= j and j < 2; ','a[k]','a[j]'),
 'const':('int **a, int k,','int32** a, int32 k,','owns a[0..2]; requires k == 0;','a[k]','a[1]'),
 'constk':('int **a, int k,','int32** a, int32 k,','owns a[0..2]; requires k == 0;','a[0]','a[k + 1]'),
 'boxes':('struct b { int *p; } *x, struct b *y,','struct b* x, struct b* y,','owns *x; owns *y;','x->p','y->p'),
 'ptrs':('int **x, int **y,','int32** x, int32** y,','owns x[0..1]; owns y[0..1];','x[0]','y[0]'),
}
P={
 'zero':'int *m = make(); C = m; Q = 0; free(m);',
 'zerolast':'int *m = make(); C = m; free(m); Q = 0;',
 'nozero':'int *m = make(); C = m; free(m);',
 'qm':'int *m = make(); Q = 0; C = m; free(m);',
}
t=open('truth','w')
for s,(p,kp,hd,C,Q) in sh.items():
    st='struct b { int *p; };\n' if s=='boxes' else ''; p=p.replace('struct b { int *p; } *x','struct b *x')
    for q,b in P.items():
        for u in ('next','after','line'):
            for g in (0,1):
                e=' C = 0;' if g else ''
                b2=b+e
                body={'next':W('u = C == 0; '+b2),'after':W(b2)+'\n    u = C == 0;','line':'    '+b2+' u = C == 0;'}[u].replace('C',C).replace('Q',Q)
                n=f'{s}_{q}_{u}_{g}'; os.makedirs(n,exist_ok=True)
                c=H.replace('PAR',p).replace('BODY',('    '+C+' = 0; '+Q+' = 0;\n')+body); c=c.replace('#include <stdlib.h>\n','#include <stdlib.h>\n'+st)
                open(n+'/a.c','w').write(c); open(n+'/a.click','w').write(K.replace('KPAR',kp).replace('HEAD',hd).replace('LOOP','' if u=='line' else L)); t.write(f'{n} {g} {s} {q} {u}\n')
