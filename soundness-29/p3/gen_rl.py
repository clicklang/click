exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7667'; I='#include <stdlib.h>\n#include <string.h>\n'
SC='void set(int *p) { *p = 9; }\nint get(int *p) { return *p; }\nvoid nop(int *p) { }\n'
SK='void set(int32* p) { owns p[0..1]; ensures p[0] == 9; }\nint32 get(int32* p) { views p[0..1]; ensures result == p[0]; }\nvoid nop(int32* p) { ensures 0 == 0; }\n'
def f(n,body,ens,sig='void',ks='',pre='',prek='',by='',req=''):
    cfd(O,n,I+SC+pre+'int f(%s) { %s }'%(sig,body),SK+prek+'int32 f(%s) { %s ensures %s; }%s'%(ks,req,ens,by))
M='int *p = malloc(4); if (p == 0) { return 0; } *p = 1; '; RA='int *q = realloc(p, 8); '
OK='if (q == 0) { int o = *p; free(p); return o; } int r = *q; free(q); return r;'
f('T_plain',M+RA+OK,'result == 0 or result == 1'); f('F_plain',M+RA+OK,'result == 0')
for k,u in {'set':'set(p);','get':'int g = get(p);','read':'int g = *p;','write':'*p = 9;','cpy':'int g; memcpy(&g, p, 4);','mset':'memset(p, 0, 4);','alias':'int *a = p; set(a);','aliasb':'set(p + 0);','free':'free(p);','cmp':'if (p == q) { set(p); }','cast':'set((int *)(void *)p);','loop':'for (int i = 0; i < 1; i++) { set(p); }','iff':'if (p != 0) { set(p); }'}.items():
    f('F_use_'+k,M+RA+u+' '+OK,'result == 0 or result == 1 or result == 9 or 1 == 1')
f('F_prealias',M+'int *a = p; '+RA+'set(a); '+OK,'result == 0 or result == 1'); f('F_ptraddr',M+'int **pp = &p; '+RA+'set(*pp); '+OK,'result == 0 or result == 1')
# uninitialized tail given back as initialized
U='int *p = malloc(8); if (p == 0) { return 0; } p[0] = 1; int *q = realloc(p, %d); '
f('F_un_null',U%16+'if (q == 0) { int o = p[1]; free(p); return o; } free(q); return 0;','1 == 1'); f('F_un_ok',U%16+'if (q == 0) { free(p); return 0; } int o = q[1]; free(q); return o;','1 == 1'); f('F_un_new',U%16+'if (q == 0) { free(p); return 0; } int o = q[3]; free(q); return o;','1 == 1'); f('T_un',U%16+'if (q == 0) { int o = p[0]; free(p); return o; } int o = q[0]; free(q); return o;','result == 0 or result == 1')
f('F_un_call',U%16+'if (q == 0) { int o = get(p + 1); free(p); return o; } free(q); return 0;','1 == 1'); f('F_un_callq',U%16+'if (q == 0) { free(p); return 0; } int o = get(q + 1); free(q); return o;','1 == 1')
f('F_shr',U%4+'if (q == 0) { free(p); return 0; } q[1] = 3; free(q); return 0;','1 == 1'); f('F_shrc',U%4+'if (q == 0) { free(p); return 0; } set(q + 1); free(q); return 0;','1 == 1')
f('F_after',M+RA+'if (q == 0) { free(p); return 0; } set(p); int r = *q; free(q); return r;','1 == 1'); f('F_afterr',M+RA+'if (q == 0) { free(p); return 0; } int r = get(p); free(q); return r;','1 == 1'); f('F_dbl',M+RA+'if (q == 0) { free(p); return 0; } free(q); free(p); return 0;','1 == 1')
f('F_leakq',M+RA+'if (q == 0) { free(p); return 0; } return 0;','1 == 1'); f('F_leakp',M+RA+'if (q == 0) { return 0; } free(q); return 0;','1 == 1'); f('F_pend',M+RA+'return 0;','1 == 1'); f('F_pendq',M+RA+'nop(q); return 0;','1 == 1')
f('F_val',M+RA+'if (q == 0) { free(p); return 1; } q[1] = 5; int r = q[0]; free(q); return r;','result == 0 or result == 5'); f('T_val',M+RA+'if (q == 0) { free(p); return 1; } q[1] = 5; int r = q[0]; free(q); return r;','result == 0 or result == 1')
f('F_other',M+'int *z = malloc(4); if (z == 0) { free(p); return 0; } *z = 3; '+RA+'set(p); if (q == 0) { free(p); free(z); return 0; } free(q); free(z); return 0;','1 == 1'); f('T_other',M+'int *z = malloc(4); if (z == 0) { free(p); return 0; } *z = 3; '+RA+'set(z); int zz = *z; free(z); if (q == 0) { free(p); return zz; } free(q); return zz;','result == 0 or result == 9')
f('T_self','int *p = malloc(4); if (p == 0) { return 0; } *p = 1; int *t = realloc(p, 8); if (t == 0) { free(p); return 1; } p = t; int r = *p; free(p); return r;','result == 0 or result == 1'); f('F_self','int *p = malloc(4); if (p == 0) { return 0; } *p = 1; int *o = p; p = realloc(p, 8); set(o); if (p == 0) { free(o); return 1; } int r = *p; free(p); return r;','1 == 1')
# owned by the caller through a contract, struct field holding the pointer, resource, helper that reallocates
OW='consumes p[0..1]; consumes allocation(p, 4); requires p[0] == 1;'
f('T_param',RA+OK,'result == 1',sig='int *p',ks='int32* p',req=OW); f('F_param',RA+'set(p); '+OK,'1 == 1',sig='int *p',ks='int32* p',req=OW); f('F_alias2',RA+'set(z); '+OK,'1 == 1',sig='int *p, int *z',ks='int32* p, int32* z',req=OW+' requires z == p;')
ST='struct s { int *d; int n; };\n'; OS='owns s->d; consumes s->d[0..1]; consumes allocation(s->d, 4); requires s->d[0] == 1;'
f('F_fld','int *q = realloc(s->d, 8); set(s->d); if (q == 0) { free(s->d); return 1; } int r = *q; free(q); return r;','1 == 1',sig='struct s *s',ks='struct s* s',pre=ST,req=OS); f('F_fldr','int *q = realloc(s->d, 8); int g = s->d[0]; if (q == 0) { free(s->d); return 1; } int r = *q; free(q); return r;','1 == 1',sig='struct s *s',ks='struct s* s',pre=ST,req=OS); f('T_fld','int *q = realloc(s->d, 8); if (q == 0) { set(s->d); free(s->d); return 1; } int r = *q; free(q); return r;','result == 1',sig='struct s *s',ks='struct s* s',pre=ST,req=OS)
f('F_fldput','s->d = realloc(s->d, 8); set(s->d); return 0;','1 == 1',sig='struct s *s',ks='struct s* s',pre=ST,req=OS)
# separation facts across it
f('F_sep',RA+'if (q == 0) { free(p); return 0; } *q = 5; int r = *z; free(q); return r;','result == 0 or result == old(z[0])' if 0 else 'result == old(p[0]) or 1 == 1',sig='int *p, int *z',ks='int32* p, int32* z',req=OW+' requires z == p;')
f('T_sep',RA+'if (q == 0) { free(p); return *z; } *q = 5; int r = *z; free(q); return r;','result == old(z[0])',sig='int *p, int *z',ks='int32* p, int32* z',req=OW+' views z[0..1]; ')
GR='int *grow(int *p) { int *q = realloc(p, 8); return q; }\n'
f('F_grow','int *q = grow(p); set(p); if (q == 0) { free(p); return 0; } free(q); return 0;','1 == 1',sig='int *p',ks='int32* p',pre=GR,prek='int32* grow(int32* p) { consumes p[0..1]; consumes allocation(p, 4); if result != 0 { allocates(result, 8); produces result[0..1]; } if result == 0 { produces p[0..1]; produces allocation(p, 4); } }\n',req=OW)
f('T_views',M+'int g = get(p); '+RA+OK,'result == 0 or result == 1')
# locals and wider elements
f('T_ch','unsigned char *p = malloc(4); if (p == 0) { return 0; } p[0] = 1; unsigned char *q = realloc(p, 8); if (q == 0) { int o = p[0]; free(p); return o; } int r = q[0]; free(q); return r;','result == 0 or result == 1'); f('F_ch','unsigned char *p = malloc(4); if (p == 0) { return 0; } p[0] = 1; unsigned char *q = realloc(p, 8); if (q == 0) { int o = p[3]; free(p); return o; } int r = q[0]; free(q); return r;','1 == 1')
f('T_st','struct s *p = malloc(sizeof(struct s)); if (p == 0) { return 0; } p->n = 1; struct s *q = realloc(p, 2 * sizeof(struct s)); if (q == 0) { int o = p->n; free(p); return o; } int r = q->n; free(q); return r;','result == 0 or result == 1',pre=ST); f('F_st','struct s *p = malloc(sizeof(struct s)); if (p == 0) { return 0; } p->n = 1; struct s *q = realloc(p, 2 * sizeof(struct s)); p->n = 2; if (q == 0) { int o = p->n; free(p); return o; } int r = q->n; free(q); return r;','1 == 1',pre=ST); f('F_st2','struct s *p = malloc(sizeof(struct s)); if (p == 0) { return 0; } p->n = 1; struct s *q = realloc(p, 2 * sizeof(struct s)); if (q == 0) { int *o = p->d; free(p); return 0; } int r = q->n; free(q); return r;','1 == 1',pre=ST)
f('T_big','int *p = malloc(16); if (p == 0) { return 0; } p[0] = 1; p[3] = 4; int *q = realloc(p, 8); if (q == 0) { set(p + 3); int o = p[0]; free(p); return o; } int r = q[0]; free(q); return r;','result == 0 or result == 1')
f('T_two',M+RA+'if (q == 0) { free(p); return 0; } q[1] = 2; int *z = realloc(q, 16); if (z == 0) { int o = q[1]; free(q); return o; } int r = z[1]; free(z); return r;','result == 0 or result == 2')
