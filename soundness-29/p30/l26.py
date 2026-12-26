import subprocess,os,sys
S=os.environ['S']; bs=sys.argv[1].split(',')
C='''#include <stdlib.h>
struct h { int *f; int *g; };
int *id(int *x) { return x; }
int *adv(int *x) { return x + 1; }
int *pick(int *x, int *y) { return y; }
int isnull(int *x) { return x == 0; }
int *mk(void);
'''
K='''int32* id(int32* x) { ensures result == x; }
int32* adv(int32* x) { requires viewable(memory(x[0..2])); views x[0..2]; ensures result == x + 1; }
int32* pick(int32* x, int32* y) { ensures result == y; }
int32 isnull(int32* x) { ensures 0 <= result; ensures result <= 1; }
extern int32* mk() { allocates(result, 12); produces result[0..3]; ensures result != 0; }
'''
def go(n,sig,ks,body,k):
    f='n/%s.md'%n; open(f,'w').write('# x\n```c filename=t.c\n%sint f(%s) { %s }\n```\n```click\nverifying "t.c";\n%sint32 f(%s) { %s }\n```\n```expect\npass\n```\n'%(C,sig,body,K,ks,k)); o=[]
    for b in bs:
        p=subprocess.run([S+'/bin/click-'+b,'verify',f],capture_output=True,text=True); z=' '.join((p.stdout+p.stderr).split()); o.append('ACC' if p.returncode==0 else 'freed' if 'into a freed' in z else 'REF '+z[:110])
    print(n.ljust(6),*o,'|',(k.split(' consumes')[0] if n[0]=='A' else body)[:90],flush=True)
S3=('int *p, int *r, int n','int32* p, int32* r, int32 n'); T=' consumes p[0..3]; consumes allocation(p, 12); requires p != 0; ensures 0 == 0;'
for i,r in enumerate(('','requires address(r) == address(p);','requires r == p or r == p + 1;','requires r - 1 == p;','requires p == r - 1;','requires r + 1 == p + 1;','requires r + 1 == p + 2;','requires r + 2 == p + 3;','requires r + n == p + n;','requires r - p == 0;','requires r == (if n == 0 { p } else { p + 1 });','requires forall (k: int32) { k == n implies r == p + k }; requires n == 0;','requires (0..3).any(|k| { r == p + k });')):
    go('A%d'%i,*S3,'free(p); return r == 0;',r+T)
for j,b in enumerate(('free(p); if (r) return 1; return 0;','free(p); id(r); return 0;','free(p); int *zz = r; return zz == r;','free(p); return !r;')): go('Aa%d'%j,*S3,b,'requires address(r) == address(p);'+T)
for j,b in enumerate(('if (r != p) { free(p); return 0; } free(p); return r == 0;','if (r != p + 1) { free(p); return 0; } free(p); return r == 0;','if ((unsigned long)r != (unsigned long)p) { free(p); return 0; } free(p); return r == 0;')): go('B%d'%j,*S3,b,T)
go('C0',*S3,'free(p); int *w = r; return 0;','requires r == p;'+T)
for j,b in enumerate(('int *u = id(p); u = u + 1; free(p); return u == 0;','int *u = id(p); u = id(u + 1); free(p); return u == 0;','int *u = id(p); u = adv(u); free(p); return u == 0;')): go('Da%d'%j,*S3,b,'requires r == p;'+T)
for j,b in enumerate(('r = id(r); free(p); return r == 0;','int *u = id(r); free(p); return u == 0;','int *u = id(r); u = id(u); free(p); return u == 0;','int *u = pick(p, r); free(p); return u == 0;','int *u = id(r); free(p); return u == u;','int *u = id(r); free(p); return isnull(u);','int *u = id(r + 1); free(p); return u == 0;')): go('Db%d'%j,*S3,b,'requires r == p + 1;'+T)
go('Dc','int *p, int *r, int n, int *q','int32* p, int32* r, int32 n, int32* q','free(p); return r == 0;','requires r == q + 1; requires q == p + 1;'+T)
E5=('int *p, int *q, int *r, int *t, int n','int32* p, int32* q, int32* r, int32* t, int32 n'); TE=' requires p != 0; requires q != 0; consumes p[0..3]; consumes allocation(p, 12); consumes q[0..3]; consumes allocation(q, 12); ensures 0 == 0;'; I='int c = 0; int *u; int *z; struct h l; '
for n,r,b in (('E1499','requires r == p; requires t == q + 1;','r = id(t); free(q); z = pick(p, p); l.g = z; t = id(p); free(p); c = c + 0; c = c + (r == r); t = mk(); free(t); return c;'),
 ('E2597','requires p == r; requires t == r + 1;','r = p; if (n) { u = pick(t, q); } else { u = p; u = p; } l.g = q; t = id(t); free(r); free(l.g); c = c + 0; c = c + 0; id(t); return c;'),
 ('E2739','requires r == q; requires t == r + 1;','t = id(t); free(r); free(p); if (n) { c = c + 0; c = c + 0; } else { c = c + 0; } c = c + 0; c = c + 0; if (n) { c = c + (t == t); } c = c + 0; return c;'),
 ('E2917','requires r == p; requires t == p + 1;','r = adv(q); r = id(t); if (n) { u = q; } else { free(p); u = q; } l.f = q; if (n == 0) { c = c + (r == r); } if (n != 0) { free(p); } free(q); return c;')): go(n,*E5,I+b,r+TE)
go('CTRL',*S3,'free(p); return r == 0;','requires r == p + n; requires n == 3; consumes p[0..3]; consumes allocation(p, 12); views r[0..1]; ensures 0 <= result;')
