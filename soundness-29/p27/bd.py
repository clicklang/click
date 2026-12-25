import subprocess,os,sys
S=os.environ['S']
T='''# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; int *q; };
void nop(int *g) { *g = 1; }
void ro(int *g) { }
int h(struct bx *b, int *p, int *g) { %s }
```
```click
verifying "t.c";
void nop(int32* g) { owns g[0..1]; }
void ro(int32* g) { views g[0..1]; }
int32 h(struct bx* b, int32* p, int32* g) { %s requires b->p == p; owns g[0..2]; consumes p[0..1]; consumes allocation(p, 4); ensures %s; }
```
```expect
pass
```
'''
E='if (r == 0) { return 1; } return 0;'; Q='if (r == p) { free(p); return 1; } free(p); return 0;'
V='views b->p;'
for n,b,r,e,want in (('base','free(p); int *r = b->p; '+E,V,'0 == 0','REF'),('store','free(p); *g = 1; int *r = b->p; '+E,V,'0 == 0','REF'),('store2','free(p); g[1] = 1; g[0] = 2; int *r = b->p; '+E,V,'0 == 0','REF'),
 ('nop','free(p); nop(g); int *r = b->p; '+E,V,'0 == 0','REF'),('ro','free(p); ro(g); int *r = b->p; '+E,V,'0 == 0','REF'),('sib','free(p); b->q = 0; int *r = b->p; '+E,'owns b->p; owns b->q;','0 == 0','REF'),
 ('ownstore','free(p); *g = 1; int *r = b->p; '+E,'owns b->p;','0 == 0','REF'),('mid','free(p); int *z = b->p; *g = 1; int *r = b->p; '+E,V,'0 == 0','REF'),('before','int *z = b->p; free(p); *g = 1; int *r = b->p; '+E,V,'0 == 0','REF'),
 ('storefirst','*g = 1; free(p); int *r = b->p; '+E,V,'0 == 0','REF'),('nopfirst','nop(g); free(p); int *r = b->p; '+E,V,'0 == 0','REF'),
 ('nofree_store','*g = 1; int *r = b->p; '+Q,V,'result == 1','ok'),('nofree_nop','nop(g); int *r = b->p; '+Q,V,'result == 1','ok'),('nofree_store_own','*g = 1; int *r = b->p; '+Q,'owns b->p;','result == 1','ok'),
 ('mallocstore','free(p); int *q = malloc(4); if (q == 0) { return 0; } *q = 1; free(q); int *r = b->p; '+E,V,'0 == 0','REF')):
    f='nm/b_%s.md'%n; open(f,'w').write(T%(b,r,e)); o=[]
    for bb in sys.argv[1].split(','):
        x=subprocess.run([S+'/bin/click-'+bb,'verify',f],capture_output=True,text=True); o.append('ok ' if x.returncode==0 else 'REF')
    print('%-18s want %s  got %s %s'%(n,want,' '.join(o),'' if o[-1].strip()==want else '<<<'))
