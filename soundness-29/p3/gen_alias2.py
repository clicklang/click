import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7627b'
os.makedirs(B, exist_ok=True); os.chdir(B)
def cf(n,c,k):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(c+'\n'); open(n+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(n+'/e','w').write(n)
I='int g(int **pp, int *q, int i, int j) { int *r = *pp; %s }'
K=lambda extra,by='',o='owns q[0..4];',ens='result == 1':'int32 g(int32** pp, int32* q, int32 i, int32 j) { views pp[0..1]; %s requires 0 <= i and i < 4; requires 0 <= j and j < 4; %s ensures %s; } %s'%(o,extra,ens,by)
b='r[i] = 1; q[j] = 2; return r[i];'; E='requires *pp == q; requires i != j;'
cf('T_ne',I%b,K(E)); cf('T_lt',I%b,K('requires *pp == q; requires i < j;')); cf('T_const',I%'r[0] = 1; q[1] = 2; return r[0];',K('requires *pp == q;')); cf('T_offc',I%'r[1] = 1; q[0] = 2; return r[1];',K('requires *pp == q;'))
cf('T_qq',I%'q[i] = 1; q[j] = 2; return q[i];',K(E)); cf('T_rr',I%'r[i] = 1; r[j] = 2; return r[i];',K(E)); cf('T_qr',I%'q[i] = 1; r[j] = 2; return q[i];',K(E))
cf('T_shiftc','int g(int **pp, int *q) { int *r = *pp; *r = 1; *q = 2; return *r; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..2]; requires *pp == q + 1; ensures result == 1; }')
cf('T_shiftc2','int g(int **pp, int *q) { int *r = *pp; r[0] = 1; q[2] = 2; return r[0]; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..4]; requires *pp == q; ensures result == 1; }')
cf('T_neh1',I%b,K(E,'by { step(); step(); step(); have r[i] == 1 by { close(); } step(); close(); }')); cf('T_neh2',I%b,K(E,'by { step(); step(); have r == q by { close(); } step(); have r[i] == 1 by { close(); } step(); close(); }'))
cf('T_neh3',I%b,K(E,'by { step(); step(); have q[i] == 1 by { close(); } step(); have q[i] == 1 by { close(); } step(); close(); }')); cf('T_nerew',I%b,K(E,'by { step(); step(); have r == q by { close(); } have q[i] == 1 by { close(); } step(); have q[i] == 1 by { close(); } have r[i] == 1 by { rewrite(r == q); close(); } step(); close(); }'))
cf('T_param','int g(int *r, int *q, int i, int j) { r[i] = 1; q[j] = 2; return r[i]; }','int32 g(int32* r, int32* q, int32 i, int32 j) { owns q[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4; requires r == q; requires i != j; ensures result == 1; }')
cf('T_sepi',I%b,K('',o='owns q[0..4]; owns (*pp)[0..4];')); cf('T_sepl','int g(int **pp, int *q) { int *r = *pp; r[0] = 1; r[1] = 1; r[2] = 1; q[0] = 2; q[1] = 2; return r[0] + r[2]; }','int32 g(int32** pp, int32* q) { views pp[0..1]; owns q[0..4]; owns (*pp)[0..4]; ensures result == 2; }')
SF='struct s { int a; int b; };\nint g(struct s **pp, struct s *q) { struct s *r = *pp; %s }'; KF='int32 g(struct s** pp, struct s* q) { views pp[0..1]; owns *q; requires *pp == q; ensures %s; }'
cf('T_fld',SF%'r->a = 1; q->b = 2; return r->a;',KF%'result == 1'); cf('F_fld',SF%'r->b = 1; q->b = 2; return r->b;',KF%'result == 1'); cf('T_fldc',SF%'r->b = 1; q->b = 2; return r->b;',KF%'result == 2')
cf('T_kept','struct n { int v; struct n *next; };\nint g(struct n *a, int *q) { struct n *b = a->next; b->v = 1; *q = 2; return b->v; }','int32 g(struct n* a, int32* q) { views a->next; owns a->next->v; owns q[0..1]; ensures result == 1; }')
cf('T_resk','struct n { int v; struct n *next; };\nint g(struct n *a, int *q) { struct n *b = a->next; b->v = 1; *q = 2; return b->v; }','resource l(a: struct n*) { owns a->next; owns a->next->v; }\nint32 g(struct n* a, int32* q) { owns l(a); owns q[0..1]; ensures result == 1; } by { unfold(l(a)); step_until(function.exit); fold(l(a)); close(); }')
cf('T_viewk','int g(int **pp, int *q) { int *r = *pp; int v = *r; *q = 2; return *r == v; }','int32 g(int32** pp, int32* q) { views pp[0..1]; views (*pp)[0..1]; owns q[0..1]; ensures result == 1; }')
