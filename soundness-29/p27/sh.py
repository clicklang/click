import subprocess,os,sys
S=os.environ['S']
E='if (r == 0) { return 1; } return 0;'; A='consumes p[0..1]; consumes allocation(p, 4); ensures 0 == 0;'
for n,top,sig,b,k in (
 ('arr0','','int **a, int *p','free(p); int *r = a[0]; '+E,'int32 h(int32** a, int32* p) { views a[0..1]; requires a[0] == p; '+A+' }'),
 ('arr1','','int **a, int *p','free(p); int *r = a[1]; '+E,'int32 h(int32** a, int32* p) { views a[0..2]; requires a[1] == p; '+A+' }'),
 ('arri','','int **a, int i, int n, int *p','free(p); int *r = a[i]; '+E,'int32 h(int32** a, int32 i, int32 n, int32* p) { views a[0..n]; requires 0 <= i and i < n; requires a[i] == p; '+A+' }'),
 ('arri_o','','int **a, int i, int n, int *p','free(p); int *r = a[i]; '+E,'int32 h(int32** a, int32 i, int32 n, int32* p) { owns a[0..n]; requires 0 <= i and i < n; requires a[i] == p; '+A+' }'),
 ('arri_r','','int **a, int i, int n, int *p','int *z = a[i]; free(p); int *r = a[i]; '+E,'int32 h(int32** a, int32 i, int32 n, int32* p) { views a[0..n]; requires 0 <= i and i < n; requires a[i] == p; '+A+' }'),
 ('glob','int *gp;','int *p','free(p); int *r = gp; '+E,'int32 h(int32* p) { views gp; requires gp == p; '+A+' }'),
 ('glob_o','int *gp;','int *p','free(p); int *r = gp; '+E,'int32 h(int32* p) { owns gp; requires gp == p; '+A+' }'),
 ('nest','struct in { int *p; }; struct o { struct in *n; };','struct o *b, int *p','free(p); int *r = b->n->p; '+E,'int32 h(struct o* b, int32* p) { views b->n; views b->n->p; requires b->n->p == p; '+A+' }'),
 ('nest_o','struct in { int *p; }; struct o { struct in *n; };','struct o *b, int *p','free(p); int *r = b->n->p; '+E,'int32 h(struct o* b, int32* p) { owns b->n; owns b->n->p; requires b->n->p == p; '+A+' }'),
 ('whole','struct bx { int *p; int *q; };','struct bx *b, int *p','free(p); int *r = b->p; '+E,'int32 h(struct bx* b, int32* p) { views *b; requires b->p == p; '+A+' }'),
 ('byptr','struct bx { int *p; int *q; };','struct bx *b','free(b->p); int *r = b->p; '+E,'int32 h(struct bx* b) { views b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); ensures 0 == 0; }'),
 ('byptr_o','struct bx { int *p; int *q; };','struct bx *b','free(b->p); int *r = b->p; '+E,'int32 h(struct bx* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); ensures 0 == 0; }'),
 ('callfree','struct bx { int *p; int *q; };\nvoid rel(int *p) { free(p); }','struct bx *b, int *p','rel(p); int *r = b->p; '+E,'void rel(int32* p) { consumes p[0..1]; consumes allocation(p, 4); }\nint32 h(struct bx* b, int32* p) { views b->p; requires b->p == p; '+A+' }'),
 ('callfree_o','struct bx { int *p; int *q; };\nvoid rel(int *p) { free(p); }','struct bx *b, int *p','rel(p); int *r = b->p; '+E,'void rel(int32* p) { consumes p[0..1]; consumes allocation(p, 4); }\nint32 h(struct bx* b, int32* p) { owns b->p; requires b->p == p; '+A+' }'),
 ('two','struct bx { int *p; int *q; };','struct bx *b, int *p, int *q','free(p); free(q); int *r = b->p; '+E,'int32 h(struct bx* b, int32* p, int32* q) { views b->p; requires b->p == p; consumes q[0..1]; consumes allocation(q, 4); '+A+' }'),
 ('realloc','struct bx { int *p; int *q; };','struct bx *b, int *p','int *n = realloc(p, 8); if (n == 0) { free(p); return 0; } free(n); int *r = b->p; '+E,'int32 h(struct bx* b, int32* p) { views b->p; requires b->p == p; '+A+' }'),
 ('offs','struct bx { int *p; int *q; };','struct bx *b, int *p','free(p); int *r = b->p; '+E,'int32 h(struct bx* b, int32* p) { views b->p; requires b->p == p + 1; consumes p[0..2]; consumes allocation(p, 8); ensures 0 == 0; }')):
    f='nm/sh_%s.md'%n; open(f,'w').write('# x\n```c filename=t.c\n#include <stdlib.h>\n%s\nint h(%s) { %s }\n```\n```click\nverifying "t.c";\n%s\n```\n```expect\npass\n```\n'%(top,sig,b,k)); o=[]
    for bb in sys.argv[1].split(','):
        p=subprocess.run([S+'/bin/click-'+bb,'verify',f],capture_output=True,text=True); z=' '.join((p.stdout+p.stderr).split()); o.append('ACC' if p.returncode==0 else 'freed' if 'into a freed' in z or 'realloc' in z and 'indetermin' in z else 'other')
    print('%-11s'%n,*o,z[:200] if o[-1]=='other' else '')
