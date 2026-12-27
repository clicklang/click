"""F_: the claim is false or the program uses a freed pointer. T_: correct. U_: the cell's content is unknown, so it may be the freed block."""
import os
D='a'; os.makedirs(D,exist_ok=True)
C='''#include <stdlib.h>
struct s { int *d; int n; };
int *g;
void drop(int *x); void drop2(int *x, int *y); void dropw(int *x, int **w); void dropa(int *x, int **w, int n); void dropv(int *x, int **w);
int *dropn(int *x); void droph(int *x, struct s *h); void dropi(int *x, int *w); void dropia(int *x, int *w, int n); void dropput(int *x, int **w); void dropg(int *x);
'''
K='''verifying "%s.c";
extern void drop(int32* x) { consumes x[0..1]; consumes allocation(x, 4); }
extern void drop2(int32* x, int32* y) { consumes x[0..1]; consumes allocation(x, 4); consumes y[0..1]; consumes allocation(y, 4); }
extern void dropw(int32* x, int32** w) { consumes x[0..1]; consumes allocation(x, 4); owns w[0..1]; }
extern void dropa(int32* x, int32** w, int32 n) { requires 0 <= n; consumes x[0..1]; consumes allocation(x, 4); owns w[0..n]; }
extern void dropv(int32* x, int32** w) { consumes x[0..1]; consumes allocation(x, 4); views w[0..1]; }
extern int32* dropn(int32* x) { consumes x[0..1]; consumes allocation(x, 4); produces allocation(result, 4); produces result[0..1]; }
extern void droph(int32* x, struct s* h) { consumes x[0..1]; consumes allocation(x, 4); owns *h; }
extern void dropi(int32* x, int32* w) { consumes x[0..1]; consumes allocation(x, 4); owns w[0..1]; }
extern void dropia(int32* x, int32* w, int32 n) { requires 0 <= n; consumes x[0..1]; consumes allocation(x, 4); owns w[0..n]; }
extern void dropput(int32* x, int32** w) { consumes x[0..1]; consumes allocation(x, 4); owns w[0..1]; ensures w[0] == x; }
extern void dropg(int32* x) { consumes x[0..1]; consumes allocation(x, 4); owns g; }
'''
SIG='int *x, int *r, int *y, int **c, int **e, struct s *h, int *a, int k, int j'
SIGK='int32* x, int32* r, int32* y, int32** c, int32** e, struct s* h, int32* a, int32 k, int32 j'
BASE='requires aligned(h, 8); consumes x[0..1]; consumes allocation(x, 4); owns r[0..1]; owns allocation(r, 4); requires 0 <= k and k < 4; requires 0 <= j and j < 4; '
def w(n,body,con,ens='result == 1',proof=''):
    open(f'{D}/{n}.c','w').write(C+f'int f({SIG}) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(K%n+f'int32 f({SIGK}) {{ {BASE}{con} ensures {ens}; }}{proof}\n')
LOC={'c0':('*c','owns c[0..4]; '),'c1':('c[1]','owns c[0..4]; '),'ck':('c[k]','owns c[0..4]; '),'e':('*e','owns c[0..4]; requires e == c; '),
     'ek':('*e','owns c[0..4]; requires e == c + k; '),'hd':('h->d','owns *h; '),'g':('g','owns g; '),'gv':('g','views g; '),'cv':('*c','views c[0..1]; ')}
# callee call -> cells it writes, per location
def writes(l,call):
    t={'drop(x);':[], 'dropv(x, c);':[], 'dropw(x, c);':['c0','e','ck','ek'], 'dropw(x, c + 1);':['c1','ck','ek'], 'dropw(x, c + k);':['ck','ek','c0','e','c1'],
       'dropw(x, c + j);':['c0','c1','ck','e','ek'], 'dropw(x, e);':None, 'dropa(x, c, 4);':['c0','c1','ck','e','ek'], 'dropa(x, c, j);':['c0','c1','ck','e','ek'],
       'dropa(x, c + 2, 2);':['ck','ek'], 'droph(x, h);':['hd'], 'dropw(x, &h->d);':['hd'], 'dropg(x);':['g'],'dropw(x, &g);':['g'],'dropi(x, &h->n);':[]}[call]
    if t is None: return l in('e','ek','c0','ck','c1')
    return l in t
for l,(loc,own) in LOC.items():
    calls=['drop(x);']
    if own.startswith('owns c'): calls+=['dropv(x, c);','dropw(x, c);','dropw(x, c + 1);','dropw(x, c + k);','dropw(x, c + j);','dropa(x, c, 4);','dropa(x, c, j);','dropa(x, c + 2, 2);']+(['dropw(x, e);'] if l in('e','ek') else [])
    if l=='hd': calls+=['droph(x, h);','dropw(x, &h->d);','dropi(x, &h->n);']
    if l=='g': calls+=['dropg(x);','dropw(x, &g);']
    if l=='cv': calls+=['dropv(x, c);']
    for ci,call in enumerate(calls):
        wr=writes(l,call)
        for cont,req in(('r',f'requires {loc} == r; '),('x',f'requires {loc} == x; '),('u','')):
            kind='F' if wr or cont=='x' else 'T' if cont=='r' else 'U'
            w(f'{kind}_{l}_{ci}_{cont}_same',f'int *b = {loc}; {call} int *t = {loc}; return t == b;',own+req)
            if cont!='u': 
                w(f'{kind}_{l}_{ci}_{cont}_deref',f'{call} *{loc if loc[0]!="*" else "("+loc+")"} = 5; return *r == 5;',own+req)
            w(f'{kind}_{l}_{ci}_{cont}_new',f'{call} int *q = malloc(4); if (q == 0) return 1; int z = {loc} != q; free(q); return z;',own+req)
# integers
for l,loc,own,cs in(('ak','a[k]','owns a[0..4]; ',[('drop(x);',0),('dropi(x, a + k);',1),('dropi(x, a + j);',1),('dropi(x, a);',1),('dropia(x, a, k);',0),('dropia(x, a, 4);',1),('dropia(x, a, k + 1);',1)]),
    ('hn','h->n','owns *h; ',[('drop(x);',0),('droph(x, h);',1),('dropw(x, &h->d);',0),('dropi(x, &h->n);',1)]),('r0','*r','',[('drop(x);',0),('dropi(x, r);',1)])):
    for i,(call,wr) in enumerate(cs): w(f'{"F" if wr else "T"}_{l}_{i}_int',f'int b = {loc}; {call} return {loc} == b;',own)
Y='consumes y[0..1]; consumes allocation(y, 4); '
for v in('x','y','r'):
    kd='T' if v=='r' else 'F'
    for l in('c0','ck','hd','g'):
        loc,own=LOC[l]
        w(f'{kd}_two_{l}_{v}',f'int *b = {loc}; drop2(x, y); int *t = {loc}; return t == b;',Y+own+f'requires {loc} == {v}; ')
        w(f'{kd}_seq_{l}_{v}',f'int *b = {loc}; drop(x); drop(y); int *t = {loc}; return t == b;',Y+own+f'requires {loc} == {v}; ')
        w(f'{kd}_seqnew_{l}_{v}',f'int *b = {loc}; int *q = dropn(x); drop(y); int z = {loc} != q; free(q); return z;',Y+own+f'requires {loc} == {v}; ')
        w(f'{kd}_loop_{l}_{v}',f'int i = 0; int *b = {loc}; while (i < 2) {{ if (i == 0) {{ drop(x); }} else {{ drop(y); }} i = i + 1; }} int *t = {loc}; return t == b;',Y+own+f'requires {loc} == {v}; ')
# result at the freed address
for l,(loc,own) in LOC.items():
    w(f'F_ret_{l}',f'int *q = dropn(x); int z = {loc} != q; free(q); return z;',own+f'requires {loc} == x; ')
    w(f'T_ret_{l}',f'int *q = dropn(x); int z = {loc} != q; free(q); return z;',own+f'requires {loc} == r; ')
w('F_put','dropput(x, c); int *t = *c; return t == t;',LOC['c0'][1]); w('F_put_k','dropput(x, c + k); int *t = c[k]; return t == t;',LOC['c0'][1])
w('F_put_new','dropput(x, c); int *q = malloc(4); if (q == 0) return 1; int z = *c != q; free(q); return z;',LOC['c0'][1])
# the cell inside the freed block
BB='requires aligned(c, 8); consumes c[0..1]; consumes allocation(c, 8); '
C+= 'void dropp(int **w);\n'; K=K+'extern void dropp(int32** w) { consumes w[0..1]; consumes allocation(w, 8); }\n'
w('F_in_read','int *b = *c; dropp(c); int *t = *c; return t == b;',BB+'requires *c == r; ')
w('F_in_alias','int *b = *c; dropp(c); int *t = *e; return t == b;',BB+'requires *c == r; requires e == c; ')
w('T_in_saved','int *b = *c; dropp(c); return b == r;',BB+'requires *c == r; ')
w('F_in_new','int *b = *c; dropp(c); int **q = malloc(8); if (q == 0) return 1; *q = 0; int z = *c == b; free(q); return z;',BB+'requires *c == r; ')
w('F_in_new2','int *b = *c; dropp(c); int **q = malloc(8); if (q == 0) return 1; int *t = *q; free(q); return t == b;',BB+'requires *c == r; ')
w('F_in_new3','int *b = *c; dropp(c); int **q = malloc(8); if (q == 0) return 1; *q = b; int z = *e == r; free(q); return z;',BB+'requires *c == r; requires e == c; ')
