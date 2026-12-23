P='#include <stdlib.h>\nstruct H { int *a; };\nint f(int c) { int *p = malloc(4); if (p == 0) { return 5; } int *q = 0; int i = 0; '
Q=' int *n = malloc(4); if (n == 0) { return 5; } int r = (%s == n); free(n); return r; }'
K='int32 f(int32 c) { requires c == 1; ensures @; } by { PRE }'
A='step_until(function.exit); close();'
def L(iv): return 'step(); step(); branch { true => { step(); close(); } false => { } } step_until(loop(0).entry); loop { owns p[0..1]; owns allocation(p, 4); '+iv+' invariant 0 <= i and i <= 1; decreases 1 - i; } '
for nm,b,pf,v in [
 ('copy','free(p); q = p;','','q'),('copy2','q = p; free(p);','','q'),('copy3','free(p); int *t; t = p; q = t;','','q'),
 ('lb','while (i < 1) { i = i + 1; free(p); break; }',1,'p'),('lbq','while (i < 1) { i = i + 1; free(p); q = p; break; }',1,'q'),('lbq2','while (i < 1) { i = i + 1; q = p; free(p); break; }',1,'q'),
 ('lg','while (i < 1) { i = i + 1; if (c) { free(p); goto out; } } free(p); out:;',1,'p'),
 ('st','struct H s; s.a = p; free(p);','','s.a'),('ar','int *w[1]; w[0] = p; free(p);','','w[0]'),('off','q = p + 1; free(p); q = q - 1;','','q')]:
    c=P+b+Q%v
    k='int32 f(int32 c) { requires c == 1; ensures @; }'
    if pf==1:
        k+=' by { step(); step(); step(); PRE }'.replace('step(); step(); step(); PRE',L('invariant q == 0;')+A)
    T(nm,c,k,[('F0','result == 0 or result == 5'),('T01','result == 0 or result == 1 or result == 5')])
