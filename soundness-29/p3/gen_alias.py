import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7627'
os.makedirs(B, exist_ok=True); os.chdir(B)
def cf(n,c,k):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(c+'\n'); open(n+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(n+'/e','w').write(n)
def pair(n,c,k):
    # k has RES: false reading 1, true reading 2
    cf('F_'+n,c,k.replace('RES','result == 1')); cf('T_'+n,c,k.replace('RES','result == 2'))
KP='int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; requires *pp == q; ensures RES; }'
S='int g(int **pp, int *q) { %s }'
pair('base',S%'int *r = *pp; *r = 1; *q = 2; return *r;',KP)
pair('direct',S%'**pp = 1; *q = 2; return **pp;',KP)
pair('swap',S%'*q = 1; int *r = *pp; *r = 2; return *q;',KP)
pair('swapd',S%'*q = 1; **pp = 2; return *q;',KP)
pair('loc',S%'int *r = *pp; int *s = q; *r = 1; *s = 2; return *r;',KP)
pair('incr',S%'int *r = *pp; *r = 1; (*q)++; return *r;',KP)
pair('comp',S%'int *r = *pp; *r = 1; *q += 1; return *r;',KP)
pair('br',S%'int *r = *pp; *r = 1; if (r == q) { *q = 2; } else { *q = 2; } return *r;',KP)
pair('read',S%'int *r = *pp; *r = 1; int v = *r; *q = v + 1; return *r;',KP)
K2='int32 g(int32** pp, int32** qq) { views pp[0..1]; views qq[0..1]; owns (*qq)[0..1]; requires *pp == *qq; ensures RES; }'
S2='int g(int **pp, int **qq) { %s }'
pair('two',S2%'int *r = *pp; int *s = *qq; *r = 1; *s = 2; return *r;',K2); pair('twod',S2%'**pp = 1; **qq = 2; return **pp;',K2); pair('twor',S2%'int *r = *pp; int *s = *qq; *s = 1; *r = 2; return *s;',K2)
G='int *gp;\nint g(int *q) { %s }'; KG='int32 g(int32* q) { views gp; owns q[0..1]; requires gp == q; ensures RES; }'
pair('glob',G%'*gp = 1; *q = 2; return *gp;',KG); pair('globs',G%'*q = 1; *gp = 2; return *q;',KG); pair('globl',G%'int *r = gp; *r = 1; *q = 2; return *r;',KG)
GV='int x;\nint g(int *q) { %s }'; KV='int32 g(int32* q) { owns q[0..1]; requires q == &x; ensures RES; }'
pair('gvar',GV%'x = 1; *q = 2; return x;',KV); pair('gvars',GV%'*q = 1; x = 2; return *q;',KV)
KVX=KV.replace('owns q[0..1]','owns x')
pair('gvarx',GV%'x = 1; *q = 2; return x;',KVX)
ST='struct n { int v; struct n *next; };\nint g(struct n *a, struct n *b) { %s }'; KS='int32 g(struct n* a, struct n* b) { views a->next; owns b->v; requires a->next == b; ensures RES; }'
pair('list',ST%'a->next->v = 1; b->v = 2; return a->next->v;',KS); pair('listr',ST%'struct n *c = a->next; c->v = 1; b->v = 2; return c->v;',KS); pair('lists',ST%'b->v = 1; a->next->v = 2; return b->v;',KS)
SB='struct s { int a; int b; };\nint g(struct s **pp, int *q) { %s }'
pair('field',SB%'(*pp)->b = 1; *q = 2; return (*pp)->b;','int32 g(struct s** pp, int32* q) { views pp[0..1]; owns q[0..1]; requires &(*pp)->b == q; ensures RES; }')
pair('ptrcell','int g(int ***ppp, int **qq, int *a, int *b) { int **r = *ppp; *r = a; *qq = b; return **r; }','int32 g(int32*** ppp, int32** qq, int32* a, int32* b) { views ppp[0..1]; owns qq[0..1]; views a[0..1]; views b[0..1]; requires *ppp == qq; requires *a == 1; requires *b == 2; ensures RES; }')
I='int g(int **pp, int *q, int i, int j) { int *r = *pp; %s }'; KI='int32 g(int32** pp, int32* q, int32 i, int32 j) { views pp[0..1]; owns q[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4; requires *pp == q; %s ensures RES; }'
pair('idxeq',I%'r[i] = 1; q[j] = 2; return r[i];',KI%'requires i == j;'); pair('idx0',I%'r[0] = 1; q[0] = 2; return r[0];',KI%''); pair('off',I%'r = r + 1; *r = 1; q[1] = 2; return *r;',KI%'')
cf('F_idxany',(I%'r[i] = 1; q[j] = 2; return r[i];'),(KI%'').replace('RES','result == 1')); cf('T_idxne',(I%'r[i] = 1; q[j] = 2; return r[i];'),(KI%'requires i != j;').replace('RES','result == 1'))
pair('shift','int g(int **pp, int *q) { int *r = *pp; *r = 1; q[1] = 2; return *r; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..2]; requires *pp == q + 1; ensures RES; }')
pair('sz','int g(int **pp, int *q) { unsigned char *r; r = (unsigned char *)*pp; *r = 1; *q = 0; return *r + 2; }',KP)
# heap and callee
H='#include <stdlib.h>\n'
pair('call','void set(int *q) { *q = 2; }\nint g(int **pp, int *q) { int *r = *pp; *r = 1; set(q); return *r; }','void set(int32* q) { owns q[0..1]; ensures *q == 2; }\n'+KP)
pair('callr','void set(int *q) { *q = 2; }\nint g(int **pp, int *q) { *q = 1; set(*pp); return *q; }','void set(int32* q) { owns q[0..1]; ensures *q == 2; }\n'+KP)
pair('retp','int *id(int *q) { return q; }\nint g(int *q) { int *r = id(q); *r = 1; *q = 2; return *r; }','int32* id(int32* q) { ensures result == q; }\nint32 g(int32* q) { owns q[0..1]; ensures RES; }')
pair('retp2','int *id(int *q) { return q; }\nint g(int *q) { int *r = id(q); *q = 1; *r = 2; return *q; }','int32* id(int32* q) { ensures result == q; }\nint32 g(int32* q) { owns q[0..1]; ensures RES; }')
pair('retloc','int *id(int *q) { return q; }\nint g(void) { int x = 0; int *r = id(&x); *r = 1; x = 2; return *r; }','int32* id(int32* q) { ensures result == q; }\nint32 g() { ensures RES; }')
pair('retloc2','int *id(int *q) { return q; }\nint g(void) { int x = 1; int *r = id(&x); *r = 2; return x; }','int32* id(int32* q) { ensures result == q; }\nint32 g() { ensures RES; }')
pair('locpp','int g(void) { int x = 0; int *p = &x; int **pp = &p; **pp = 1; x = 2; return **pp; }','int32 g() { ensures RES; }')
pair('retglob','int x;\nint *id(void) { return &x; }\nint g(void) { int *r = id(); *r = 1; x = 2; return *r; }','int32* id() { ensures result == &x; }\nint32 g() { owns x; ensures RES; }')
pair('retglob2','int x;\nint *id(void) { return &x; }\nint g(void) { int *r = id(); x = 1; *r = 2; return x; }','int32* id() { ensures result == &x; }\nint32 g() { owns x; ensures RES; }')
pair('res',S%'int *r = *pp; *r = 1; *q = 2; return *r;','resource c(q: int32*) { owns q[0..1]; }\nint32 g(int32** pp, int32* q) { views pp[0..1]; owns c(q); requires *pp == q; ensures RES; } by { unfold(c(q)); step_until(function.exit); fold(c(q)); close(); }')
pair('u8','int g(unsigned char **pp, unsigned char *q) { unsigned char *r = *pp; *r = 1; *q = 2; return *r; }','int32 g(uint8** pp, uint8* q) { views pp[0..1]; owns q[0..1]; requires *pp == q; ensures RES; }')
pair('i64','int g(long **pp, long *q) { long *r = *pp; *r = 1; *q = 2; return (int)*r; }','int32 g(int64** pp, int64* q) { views pp[0..1]; owns q[0..1]; requires *pp == q; ensures RES; }')
pair('late','int g(int **pp, int *q) { int *r = *pp; *q = 1; if (r != q) return 2; *r = 2; return *q; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; ensures RES; }')
pair('late2','int g(int **pp, int *q) { int *r = *pp; if (r != q) return 2; *r = 1; *q = 2; return *r; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; ensures RES; }')
pair('mset','#include <string.h>\nint g(int **pp, int *q) { int *r = *pp; *r = 1; memset(q, 0, 4); return *r + 2; }',KP)
pair('mcpy','#include <string.h>\nint g(int **pp, int *q, int *s) { int *r = *pp; *r = 1; memcpy(q, s, 4); return *r; }','int32 g(int32** pp, int32* q, int32* s) { views pp[0..1]; owns q[0..1]; owns s[0..1]; requires *s == 2; requires *pp == q; ensures RES; }')
pair('scopy','struct s { int a; int b; };\nint g(struct s **pp, struct s *q, struct s *z) { struct s *r = *pp; r->a = 1; *q = *z; return r->a; }','int32 g(struct s** pp, struct s* q, struct s* z) { views pp[0..1]; owns *q; owns *z; requires z->a == 2; requires *pp == q; ensures RES; }')
pair('loop','int g(int **pp, int *q) { int *r = *pp; *r = 1; int i = 0; while (i < 1) { *q = 2; i = i + 1; } return *r; }',KP[:-1]+'} by { step(); step(); step(); loop { invariant 0 <= i and i <= 1; invariant i == 1 implies *q == 2; decreases 1 - i; } step(); close(); }')
cf('T_sep',S%'int *r = *pp; *r = 1; *q = 2; return *r;','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; owns (*pp)[0..1]; ensures result == 1; }')
cf('T_ppkeep',S%'int *r = *pp; *q = 2; return *pp == r;','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; ensures result == 1; }')
cf('T_lockeep','int g(int **pp, int *q) { int x = 1; int y = 3; *q = 2; **pp = 4; return x + y; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..1]; owns (*pp)[0..1]; ensures result == 4; }')
cf('T_gkeep','int x;\nint g(int *q) { x = 1; *q = 2; return x; }','int32 g(int32* q) { owns x; owns q[0..1]; ensures result == 1; }')
cf('T_listkeep',ST%'a->v = 1; b->v = 2; return a->v;','int32 g(struct n* a, struct n* b) { owns a->v; owns b->v; ensures result == 1; }')
