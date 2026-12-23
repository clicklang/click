exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7702d'
def t(n,b,k,c='F',req='requires n >= 0;',pr='',ens='result == 0',g='',call='make',ek='allocates(result, n);'):
    cfd(O,'%s_%s'%(c,n),'#include <stdlib.h>\nint *make(int n);\n%sint f(int n) { %s }\n'%(g,b),'extern int32* make(int32 n) { requires n >= 0; %s }\nint32 f(int32 n) { %s ensures %s; }%s\n'%(ek,req,ens,k))
M='int *a = make(n); int *b = make(n); '
E=' free(a); free(b); return r;'
ty=[('eq','int r = a == b;'),('ne','int r = !(a != b);'),('if','int r = 0; if (a == b) { r = 1; }'),('int','int r = (unsigned long)a == (unsigned long)b;'),('sub','int r = ((unsigned long)a - (unsigned long)b) == 0;'),('neg','int r = !((unsigned long)a - (unsigned long)b);'),('le','int r = (unsigned long)a <= (unsigned long)b && (unsigned long)b <= (unsigned long)a;'),('tern','int r = a == b ? 1 : 0;'),('xor','int r = ((unsigned long)a ^ (unsigned long)b) == 0;'),('ch','int r = (char *)a == (char *)b;'),('and','int r = a == b && n < 5;'),('st','int *t = a; int r = t == b;'),('plus','int r = a + 0 == b + 0;')]
for n,x in ty:
    t(n,M+x+E,'')
    t(n+'_c','int *a = make(4); int *b = make(4); '+x+E,'','T')
    t(n+'_cn','int *a = make(4); int *b = make(n); '+x+E,'','F' )
    t(n+'_pos',M+x+E,'','T',req='requires n > 0;')
    t(n+'_cell',M+x+E,'','T',req='requires n > 3;',ek='allocates(result, n); if n > 3 { produces result[0..1]; }' if 0 else 'allocates(result, n);')
for n,x in [('nul','int r = a == 0;'),('nul2','int r = !a;'),('nul3','int r = (unsigned long)a == 0;')]: t(n,M+x+E,'','T')
t('loc','int x = 1; int *a = make(n); int r = a == &x; free(a); return r;','','F'); t('loc4','int x = 1; int *a = make(4); int r = a == &x; free(a); return r;','','T'); t('par','int *a = make(n); int r = a == q; free(a); return r;','','F')
for n,x in ty[:3]: 
  for u,q,c in (('mal','n','F'),('malp','n','T'),('mal4','4','T'),('malsz','4 * (unsigned long)n','T')): t(u+n,'int *a = malloc(%s); if (a == 0) { return 0; } int *b = malloc(%s); if (b == 0) { free(a); return 0; } '%(q,q)+x+E,'',c,req='requires n %s 0; requires n < 1000;'%('>=' if u=='mal' else '>'))
