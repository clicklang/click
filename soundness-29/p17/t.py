import subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; C=[]
CX=('void uc(int *d); void ini(int *d); void ucc(unsigned char *d);\n',
'''extern void ini(int32* d) { consumes uninitialized(*d); produces *d; }
extern void uc(int32* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }
extern void ucc(uint8* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }
''')
def lo(n,body,sig='int *p',ks='int32* p',res='owns uninitialized(p[0..1]);',proof='',pre='',kpre='',top='int x; x = 1; lo(&x); return x;',tk='',cx=CX):
    c=cx[0]+pre+f'void lo({sig}) {{ {body} }}\nint top(void) {{ {top} }}\n'
    k=(cx[1]+kpre if not pre.startswith(('struct','union')) else kpre+cx[1])+f'void lo({ks}) {{ {res} }}{proof}\nint32 top() {{ ensures 0 == 0; {tk} }}\n'
    C.append((n,c,k))
def raw(n,c,k): C.append((n,CX[0]+c,CX[1]+k))
def L(inv='',n=1):
    return ' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; '+inv+' decreases 3 - i; } step_until(function.exit); close(); }'
I=('int *p, int c','int32* p, int32 c'); TC=dict(sig=I[0],ks=I[1],top='int x; x = 1; lo(&x, 1); return x;')
# names
lo('F_name','int *q = p; uc(q);')
lo('F_name2','int *q = p; int **r = &q; uc(*r);')
lo('T_name','int *q = p; uc(q); *p = 1;')
lo('T_name2','int *q = p; uc(p); *q = 1;')
two=dict(sig='int *p, int *q',ks='int32* p, int32* q',top='int x; x = 1; lo(&x, &x); return x;')
lo('F_eqpar','uc(q);',res='requires p == q; owns uninitialized(p[0..1]);',**two)
lo('T_eqpar','uc(q); *p = 1;',res='requires p == q; owns uninitialized(p[0..1]);',**two)
lo('F_eqif','if (p == q) { uc(q); }',res='requires p == q; owns uninitialized(p[0..1]);',**two)
B='struct B { int *d; int n; };\n'
bt='int x; struct B b; x = 1; b.d = &x; b.n = 1; lo(&b); return x;'
lo('F_field','uc(b->d);','struct B *b','struct B* b','views b->d; owns uninitialized(b->d[0..1]);',pre=B,top=bt)
lo('T_field','uc(b->d); b->d[0] = 1;','struct B *b','struct B* b','views b->d; owns uninitialized(b->d[0..1]);',pre=B,top=bt)
lo('F_field2','int *q = b->d; uc(q);','struct B *b','struct B* b','views b->d; owns uninitialized(b->d[0..1]);',pre=B,top=bt)
lo('F_fieldmv','int *q = b->d; int y; b->d = &y; uc(q); b->d = q;','struct B *b','struct B* b','owns b->d; owns uninitialized(b->d[0..1]); ensures b->d == old(b->d);',pre=B,top=bt)
V='struct V { int a; int b; };\n'; vt='struct V v; v.a = 1; v.b = 2; lo(&v); return v.b;'
vs=dict(sig='struct V *v',ks='struct V* v',res='owns uninitialized(*v);',pre=V,top=vt)
lo('F_mem','uc(&v->b);',**vs); lo('T_mem','uc(&v->b); v->b = 1;',**vs); lo('T_memo','uc(&v->a); v->a = 1;',**vs)
lo('F_memw','uc(&v->b); v->a = 1;',**vs)
lo('T_memlit','struct V w; w.a = 1; w.b = 2; uc(&v->b); *v = w;',**vs)
lo('F_asg','struct V w; w.a = 1; *v = w;',**vs)
lo('F_asgr','struct V w; w.a = 1; w.b = 2; uc(&w.b); *v = w;',**vs)
lo('F_asgself','struct V w; w = *v; uc(&w.b); *v = w;',**vs)
A=dict(sig='int *p',res='owns uninitialized(p[0..3]);',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x); return x[1];')
lo('F_elem','uc(p + 1);',**A); lo('F_elem2','uc(p + 1); p[0] = 1; p[2] = 1;',**A); lo('T_elem','uc(p + 1); p[1] = 1;',**A)
lo('F_all','uc(p); uc(p + 1); uc(p + 2); p[0] = 1; p[2] = 1;',**A)
lo('T_all','uc(p); uc(p + 1); uc(p + 2); p[0] = 1; p[1] = 1; p[2] = 1;',**A)
Ai=dict(sig='int *p, int i',ks='int32* p, int32 i',res='requires 0 <= i and i < 3; owns uninitialized(p[0..3]);',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, 1); return x[1];')
lo('F_idx','uc(p + i);',**Ai); lo('T_idx','uc(p + i); p[i] = 1;',**Ai); lo('F_idx1','uc(p + i); p[1] = 1;',**Ai)
lo('T_idxif','if (i == 1) { uc(p + i); p[1] = 1; }',**Ai); lo('F_idx2','uc(p + i); if (i == 1) { p[1] = 1; }',**Ai)
# order: lost, written, lost again
lo('F_again','uc(p); *p = 1; uc(p);'); lo('T_again','uc(p); *p = 1; uc(p); *p = 1;')
lo('F_againini','uc(p); ini(p); uc(p);'); lo('T_againini','uc(p); ini(p);')
lo('F_first','*p = 1; uc(p);')
# branches
lo('F_arm','if (c) { uc(p); }',**TC); lo('T_arm','if (c) { uc(p); *p = 1; }',**TC); lo('F_armw','uc(p); if (c) { *p = 1; }',**TC)
lo('F_armelse','if (c) { *p = 1; } else { uc(p); }',**TC); lo('F_ret','if (c) { uc(p); return; } *p = 1;',**TC); lo('T_ret','if (c) { return; } uc(p); *p = 1;',**TC)
lo('F_goto','if (c) { uc(p); goto out; } *p = 1; out: return;',**TC); lo('T_goto','if (c) { uc(p); goto out; } return; out: *p = 1;',**TC)
lo('F_sw','switch (c) { case 1: uc(p); break; default: *p = 1; break; }',**TC); lo('T_sw','switch (c) { case 1: uc(p); default: *p = 1; break; }',**TC)
lo('F_armagain','uc(p); *p = 1; if (c) { uc(p); }',**TC)
lo('F_armboth','if (c) { uc(p); *p = 1; } else { uc(p); }',**TC)
# loops
W='int i = 0; while (i < 3) { %s i = i + 1; }'
lo('F_loop',W%'uc(p);',proof=L()); lo('T_loop',W%'uc(p); *p = 1;',proof=L()); lo('T_loopout','uc(p); '+W%''+' *p = 1;',proof=L())
lo('F_loopagain','uc(p); *p = 1; '+W%'uc(p);',proof=L())
lo('F_loopagain2','uc(p); ini(p); '+W%'uc(p);',proof=L())
lo('F_loopagainif','uc(p); *p = 1; '+W%'if (i == 1) { uc(p); }',proof=L())
lo('T_loopagain','uc(p); *p = 1; '+W%'uc(p); *p = 2;',proof=L())
lo('T_loopbefore','uc(p); '+W%'*p = 1;'+' *p = 1;',proof=L())
lo('T_loopbefore2','uc(p); '+W%'*p = 1;',proof=L())
lo('T_loopsafe','uc(p); *p = 1; '+W%'',proof=L())
lo('L_loopafter',W%'uc(p);'+' *p = 1;',proof=L())
lo('F_loopbreak','uc(p); *p = 1; '+W%'if (i == 1) { uc(p); break; }',proof=L())
lo('T_loopbreak','uc(p); *p = 1; '+W%'if (i == 1) { uc(p); break; }'+' *p = 1;',proof=L())
lo('F_loopbreak1',W%'if (i == 1) { uc(p); break; }',proof=L())
lo('F_loopret',W%'if (i == 1) { uc(p); return; }',proof=L())
lo('F_loopcont','int i = 0; while (i < 3) { i = i + 1; if (i == 1) { uc(p); continue; } }',proof=L())
lo('T_loopcont','int i = 0; while (i < 3) { i = i + 1; if (i == 1) { uc(p); *p = 1; continue; } }',proof=L())
lo('F_loopcontag','uc(p); *p = 1; int i = 0; while (i < 3) { i = i + 1; if (i == 1) { uc(p); continue; } }',proof=L())
lo('F_loopgoto','uc(p); *p = 1; '+W%'if (i == 1) { uc(p); goto out; }'+' *p = 1; out: return;',proof=L())
lo('F_for','uc(p); *p = 1; for (int i = 0; i < 3; i++) { uc(p); }',proof=L())
lo('F_do','uc(p); *p = 1; int i = 0; do { uc(p); i = i + 1; } while (i < 3);',proof=L())
lo('F_loopname','int *q = p; uc(p); *p = 1; '+W%'uc(q);',proof=L())
lo('F_loopel','uc(p + 1); p[1] = 1; '+W%'uc(p + 1);',proof=L(),**A)
lo('F_loopeli',W%'uc(p + i);',proof=L(),**A); lo('T_loopeli',W%'uc(p + i); p[i] = 1;',proof=L(),**A)
lo('F_loopelag','uc(p); uc(p + 1); uc(p + 2); p[0] = 1; p[1] = 1; p[2] = 1; '+W%'uc(p + i);',proof=L(),**A)
lo('F_loopmem','uc(&v->b); v->b = 1; '+W%'uc(&v->b);',proof=L(),**vs)
lo('F_loopinv',W%'uc(p); *p = 1; uc(p);',proof=L())
lo('F_loop2','int j = 0; uc(p); *p = 1; while (j < 2) { int i = 0; while (i < 3) { uc(p); i = i + 1; } j = j + 1; }',proof=' by { step_until(loop(0).entry); loop { invariant 0 <= j and j <= 2; decreases 2 - j; step_until(loop(1).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } } step_until(function.exit); close(); }')
# callee's callee, recursion
mk='void mid(int *q) { uc(q); }\n'; mkk='void mid(int32* q) { %s }\n'
lo('F_mid','mid(p);',pre=mk,kpre=mkk%'consumes uninitialized(*q); produces uninitialized(q[0..1]);')
lo('F_midown','mid(p);',pre=mk,kpre=mkk%'owns uninitialized(*q);')
lo('F_midc','mid(p);',pre=mk,kpre=mkk%'consumes *q; produces uninitialized(*q);',res='owns uninitialized(p[0..1]);')
lo('F_midcw','*p = 1; mid(p);',pre=mk,kpre=mkk%'consumes *q; produces uninitialized(*q);')
lo('T_mid','mid(p); *p = 1;',pre=mk,kpre=mkk%'consumes uninitialized(*q); produces uninitialized(q[0..1]);')
lo('F_rec','if (c > 0) { uc(p); lo(p, c - 1); }',res='requires 0 <= c; owns uninitialized(p[0..1]); decreases c;',**TC)
lo('T_rec','if (c > 0) { lo(p, c - 1); uc(p); *p = 1; }',res='requires 0 <= c; owns uninitialized(p[0..1]); decreases c;',**TC)
lo('F_recafter','if (c > 0) { lo(p, c - 1); uc(p); }',res='requires 0 <= c; owns uninitialized(p[0..1]); decreases c;',**TC)
# widths
CH=dict(sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..4]);')
by='unsigned char x[4]; x[0] = 1; x[1] = 1; x[2] = 1; x[3] = 1; lo(x); return x[2];'
lo('F_byte','ucc(p + 2);',top=by,**CH); lo('T_byte','ucc(p + 2); p[2] = 0;',top=by,**CH)
lo('F_wrongw','int y; uc(p); y = 1;'); lo('F_wrongel','uc(p + 1); p[2] = 1;',**A)
# two borrowed, swap
lo('F_two','uc(q); *p = 1;',res='owns uninitialized(*p); owns uninitialized(*q);',sig='int *p, int *q',ks='int32* p, int32* q',top='int x; int y; x = 1; y = 2; lo(&x, &y); return y;')
lo('F_twoown','uc(q);',res='owns *p; owns uninitialized(*q);',sig='int *p, int *q',ks='int32* p, int32* q',top='int x; int y; x = 1; y = 2; lo(&x, &y); return y;')
lo('T_two','uc(q); *q = 1;',res='owns uninitialized(*p); owns uninitialized(*q);',sig='int *p, int *q',ks='int32* p, int32* q',top='int x; int y; x = 1; y = 2; lo(&x, &y); return y;')
lo('F_ptrsel','int *q = c ? p : p; uc(q);',**TC)
# globals
raw('F_glob','int s;\nvoid lo(void) { uc(&s); }\nint top(void) { s = 1; lo(); return s; }\n','void lo() { owns uninitialized(s); }\nint32 top() { owns s; }\n')
raw('T_glob','int s;\nvoid lo(void) { uc(&s); s = 1; }\nint top(void) { s = 1; lo(); return s; }\n','void lo() { owns uninitialized(s); }\nint32 top() { owns s; }\n')
# resources
R='resource raw(p: int32*) { owns uninitialized(*p); }\n'
lo('K_fold','uc(p);',kpre=R,res='owns raw(p);',top='int x; x = 1; lo(&x); return x;')
lo('K_foldcall','ur(p);',cx=(CX[0]+'void ur(int *d);\n',CX[1]+R+'extern void ur(int32* d) { consumes a: raw(d); produces b: raw(d); }\n'))
# mixed with a view (documented escape)
vw=dict(sig='int *p, const int *q',ks='int32* p, const int32* q',top='int x; int y; x = 1; y = 2; lo(&x, &y); return x;')
lo('F_rawview','uc(p);',res='owns uninitialized(*p); views uninitialized(*q);',**vw)
lo('F_rawviewr','uc(p);',res='owns uninitialized(*p); views *q;',**vw)
lo('T_rawview','*p = 1;',res='owns uninitialized(*p); views uninitialized(*q);',**vw)
# callbacks
KC='contract void Fn(int32* d) { owns uninitialized(*d); }\ncontract void Dr(int32* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n'
cb=dict(sig='int *p, int (*h)(int *)',ks='int32* p, int32 (*h)(int32*)',kpre=KC.replace('void Fn','int32 Fn').replace('void Dr','int32 Dr'),pre='int nop(int *d) { return 0; }\n',top='int x; x = 1; lo(&x, &nop); return x;')
lo('F_cb','h(p);',res='requires Dr(h); owns uninitialized(*p);',**{**cb,'kpre':cb['kpre']+'int32 nop(int32* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n'})
lo('T_cb','h(p);',res='requires Fn(h); owns uninitialized(*p);',**{**cb,'kpre':cb['kpre']+'int32 nop(int32* d) { owns uninitialized(*d); }\n'})
lo('F_cbimpl','h(p);',res='requires Fn(h); owns uninitialized(*p);',**{**cb,'kpre':cb['kpre']+'int32 nop(int32* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n','pre':'int nop(int *d) { uc(d); return 0; }\n'})
# correct, plain use
lo('T_plain','*p = 1;'); lo('T_none',''); lo('T_locdrop','int y; uc(&y);'); lo('T_locdropw','int y; y = 1; uc(&y); y = 2; *p = y;')
lo('T_otherdrop','int y; y = 1; uc(&y); *p = 1;')
lo('T_loclooop',W%'int y; uc(&y); y = 1;',proof=L()); lo('T_loclooop2',W%'int y; uc(&y);',proof=L())
lo('T_loclooop3','int y; '+W%'uc(&y);',proof=L())
lo('T_malloc','int *q = malloc(4); if (q == 0) return; uc(q); free(q);',cx=('#include <stdlib.h>\n'+CX[0],CX[1]))
lo('T_mallocloop',W%'int *q = malloc(4); if (q == 0) return; uc(q); free(q);',proof=L(),cx=('#include <stdlib.h>\n'+CX[0],CX[1]))
lo('T_memset','uc(p); memset(p, 0, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]))
lo('T_memcpy','int y; y = 1; uc(p); memcpy(p, &y, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]))
lo('F_memcpy','int y; memcpy(p, &y, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]))
lo('F_memcpyuc','int y; y = 1; uc(&y); memcpy(p, &y, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]))
lo('F_memcpyel','int y[3]; y[0] = 1; memcpy(p, y, 12);',cx=('#include <string.h>\n'+CX[0],CX[1]),**A)
lo('F_memcpyloop','int y; '+W%'memcpy(p, &y, 4);',proof=L(),cx=('#include <string.h>\n'+CX[0],CX[1]))
lo('F_memcpych','int y; memcpy(p, &y, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]),sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..4]);',top=by)
lo('T_memcpych','int y; memcpy(p, &y, 4); memset(p, 0, 4);',cx=('#include <string.h>\n'+CX[0],CX[1]),sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..4]);',top=by)
U='union U { int i; unsigned char c; };\n'
lo('Q_union','u->c = 1;','union U *u','union U* u','owns uninitialized(*u);',pre=U,top='union U u; u.i = 1; lo(&u); return u.i;')
lo('T_consume','uc(p);',res='consumes uninitialized(*p); produces uninitialized(p[0..1]);',top='int x; x = 1; lo(&x); x = 2; return x;')
lo('T_varlen','int i = 0; while (i < n) { p[i] = i; i = i + 1; }',sig='int *p, int n',ks='int32* p, int32 n',res='requires 0 <= n; owns uninitialized(p[0..n]);',top='int x[2]; lo(x, 2); return 0;',proof=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; decreases n - i; } step_until(function.exit); close(); }')
N=(CX[0]+'void ucn(int *d, int n);\n',CX[1]+'extern void ucn(int32* d, int32 n) { requires 0 <= n; consumes uninitialized(d[0..n]); produces uninitialized((d + 0)[0..n]); }\n')
NV=dict(sig='int *p, int n',ks='int32* p, int32 n',cx=N)
lo('F_varlen','ucn(p, n);',res='requires 0 <= n; owns uninitialized(p[0..n]);',top='int x[2]; x[0] = 1; x[1] = 2; lo(x, 2); return x[1];',**NV)
lo('F_varlen1','ucn(p, n); p[0] = 1;',res='requires 1 <= n; owns uninitialized(p[0..n]);',top='int x[2]; x[0] = 1; x[1] = 2; lo(x, 2); return x[1];',**NV)
lo('F_varlenk','ucn(p, n);',res='requires n == 1; owns uninitialized(p[0..1]);',top='int x; x = 1; lo(&x, 1); return x;',**NV)
lo('T_varlenk','ucn(p, n); *p = 1;',res='requires n == 1; owns uninitialized(p[0..1]);',top='int x; x = 1; lo(&x, 1); return x;',**NV)
lo('F_varloop','ucn(p, n); p[0] = 1; '+W%'ucn(p, n);',res='requires n == 1; owns uninitialized(p[0..1]);',top='int x; x = 1; lo(&x, 1); return x;',proof=L(),**NV)
lo('T_var0','ucn(p, n);',res='requires n == 0; owns uninitialized(p[0..1]);',top='int x; x = 1; lo(&x, 0); return x;',**NV)

# second round
lo('F_uccfield','ucc(v->c);',sig='struct C *v',ks='struct C* v',res='owns uninitialized(*v);',pre='struct C { int n; unsigned char c[4]; };\n',top='struct C v; v.n = 1; v.c[0] = 1; v.c[1] = 1; v.c[2] = 1; v.c[3] = 1; lo(&v); return v.c[0];')
lo('F_nest','uc(&v->in.b);',sig='struct O *v',ks='struct O* v',res='owns uninitialized(*v);',pre=V+'struct O { int h; struct V in; };\n',top='struct O v; v.h = 1; v.in.a = 1; v.in.b = 2; lo(&v); return v.in.b;')
lo('T_nest','uc(&v->in.b); v->in.b = 3;',sig='struct O *v',ks='struct O* v',res='owns uninitialized(*v);',pre=V+'struct O { int h; struct V in; };\n',top='struct O v; v.h = 1; v.in.a = 1; v.in.b = 2; lo(&v); return v.in.b;')
UV=(CX[0]+V+'void ucv(struct V *d);\n',CX[1]+'extern void ucv(struct V* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n')
v2=dict(sig='struct V *v',ks='struct V* v',res='owns uninitialized(*v);',top=vt,cx=UV)
lo('F_whole','ucv(v);',**v2); lo('F_wholea','ucv(v); v->a = 1;',**v2); lo('T_whole','ucv(v); v->a = 1; v->b = 2;',**v2)
lo('T_wholeasg','struct V w; w.a = 1; w.b = 2; ucv(v); *v = w;',**v2)
lo('F_wholeloop',W%'ucv(v); v->a = 1;',proof=L(),**v2); lo('T_wholeloop',W%'ucv(v); v->a = 1; v->b = 2;',proof=L(),**v2)
P3='struct P { unsigned char c; int n; };\n'
UP=(CX[0]+P3+'void ucp(struct P *d);\n',CX[1]+'extern void ucp(struct P* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n')
lo('T_pad','ucp(v); v->c = 1; v->n = 2;',sig='struct P *v',ks='struct P* v',res='owns uninitialized(*v);',top='struct P v; v.c = 1; v.n = 2; lo(&v); return v.n;',cx=UP)
lo('F_pad','ucp(v); v->c = 1;',sig='struct P *v',ks='struct P* v',res='owns uninitialized(*v);',top='struct P v; v.c = 1; v.n = 2; lo(&v); return v.n;',cx=UP)
# a piece at a time, overlapping, longer later
N3=(CX[0]+'void uc3(int *d);\nvoid uc2(int *d);\n',CX[1]+'extern void uc3(int32* d) { consumes uninitialized(d[0..3]); produces uninitialized((d + 0)[0..3]); }\nextern void uc2(int32* d) { consumes uninitialized(d[0..2]); produces uninitialized((d + 0)[0..2]); }\n')
a3={**A,'cx':N3}
lo('F_piece','uc(p); p[0] = 1; uc3(p); p[0] = 1; p[2] = 1;',**a3)
lo('F_piece2','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1; uc(p + 1);',**a3)
lo('F_piece3','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1; uc2(p); p[0] = 1;',**a3)
lo('F_piece4','uc2(p + 1); p[2] = 1;',**a3)
lo('F_piece5','uc3(p); p[0] = 1; uc(p); p[0] = 1;',**a3)
lo('T_piece','uc(p); p[0] = 1; uc3(p); p[0] = 1; p[1] = 1; p[2] = 1;',**a3)
lo('T_piece2','uc3(p); ini(p); ini(p + 1); ini(p + 2);',**a3)
lo('F_pieceini','uc3(p); ini(p); ini(p + 2);',**a3)
lo('T_fillloop','uc3(p); int i = 0; while (i < 3) { p[i] = i; i = i + 1; }',proof=L('invariant (0..i).all(|k| { defined(p[k]) });'),**a3)
lo('F_fillloop','uc3(p); int i = 0; while (i < 2) { p[i] = i; i = i + 1; }',proof=L().replace('i <= 3','i <= 2').replace('3 - i','2 - i'),**a3)
# loop-carried
lo('F_lhalf','uc(p); '+W%''+' if (c) { *p = 1; }',proof=L(),**TC)
lo('F_lcond',W%'if (c) { uc(p); }',proof=L(),**TC)
lo('F_lwrite1',W%'if (i == 0) { *p = 1; } uc(p);',proof=L())
lo('F_lset',W%'if (i > 0) { uc(p); } else { *p = 1; }',proof=L())
lo('T_lset',W%'if (i > 0) { uc(p); *p = 1; }',proof=L())
lo('F_linit','*p = 1; '+W%'uc(p);',proof=L())
lo('T_linit','*p = 1; '+W%'uc(p); *p = 2;',proof=L())
lo('F_two2',W%'uc(p);'+' '+'i = 0; while (i < 3) { i = i + 1; }',proof=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } step_until(loop(1).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } step_until(function.exit); close(); }')
lo('F_brk2',W%'if (c == 1) { uc(p); break; } if (c == 2) { break; }',proof=L(),**TC)
lo('F_brkw',W%'if (c == 1) { uc(p); break; } if (c == 2) { *p = 1; break; }',proof=L(),**TC)
lo('T_brkw',W%'if (c == 1) { uc(p); *p = 1; break; } if (c == 2) { *p = 1; break; }',proof=L(),**TC)
lo('F_midloop',W%'mid(p);',proof=L(),pre=mk,kpre=mkk%'consumes uninitialized(*q); produces uninitialized(q[0..1]);')
lo('F_nameloop','int *q = p; '+W%'uc(q); q = p;',proof=L('invariant q == p;'))
lo('T_nameloop','int *q = p; '+W%'uc(q); *q = 1; q = p;',proof=L('invariant q == p;'))
# owns *p borrowed by callee as uninitialized, then lends
lo('F_ownp','uc(p);',res='owns *p;'); lo('T_ownp','uc(p); *p = 1;',res='owns *p;')
lo('F_lend','mid(p);',pre=mk,kpre=mkk%'owns uninitialized(q[0..1]);',res='owns *p;')
# pointer results
gp='int *id(int *q) { return q; }\n'; gk='int32* id(int32* q) { ensures result == q; }\n'
lo('F_idp','int *q = id(p); uc(q);',pre=gp,kpre=gk); lo('T_idp','int *q = id(p); uc(q); *q = 1;',pre=gp,kpre=gk)
lo('F_num','if (p == q) { uc(q); }',res='requires address(p) == address(q); requires p == q; owns uninitialized(p[0..1]);',**two)
lo('F_tern','uc(c ? p : p);',**TC)
lo('F_nullch','if (p) { uc(p); }'); lo('T_nullch','if (p) { uc(p); *p = 1; }'); lo('T_nullchn','if (!p) { return; } uc(p); *p = 1;')
# two paths returning
lo('F_ret2','if (c == 1) return; uc(p); if (c == 2) return; *p = 1;',**TC)
lo('T_ret2','if (c == 1) return; uc(p); if (c == 2) { *p = 5; return; } *p = 1;',**TC)
# int-returning
lo('T_status','if (c < 0) { return; } ini(p);',**TC)
lo('T_retry','uc(p); if (c) { ini(p); } else { *p = 0; }',**TC)

# third round: raw views one call deeper, raw copies
RV=(CX[0]+'void rv(int *d, const int *s);\n',CX[1]+'extern void rv(int32* d, const int32* s) { owns uninitialized(*d); views uninitialized(*s); }\n')
lo('R3F_rvdeep','int y; rv(p, &y);',cx=RV); lo('R3T_rvdeep','int y; rv(p, &y); *p = 1;',cx=RV); lo('R3F_rvinit','int y; y = 1; rv(p, &y);',cx=RV)
lo('R3F_rvown','int y; rv(p, &y);',cx=RV,res='owns *p;')
lo('R3F_rvloop',W%'rv(p, q);',proof=L(),cx=RV,res='owns uninitialized(*p); views uninitialized(*q);',**vw)
lo('R3F_rvmid','int y; mid(p, &y);',pre='void mid(int *q, const int *s) { uc(q); }\n',kpre='void mid(int32* q, const int32* s) { owns uninitialized(*q); views uninitialized(*s); }\n')
lo('R3F_rvmid2','mid(p, p + 1);',pre='void mid(int *q, const int *s) { uc(q); }\n',kpre='void mid(int32* q, const int32* s) { owns uninitialized(*q); views uninitialized(*s); }\n',**A)
M=('#include <string.h>\n'+CX[0],CX[1]); by4=dict(sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..4]);',top=by,cx=M)
lo('R3F_cp','unsigned char y[4]; memcpy(p, y, 4);',**by4); lo('R3F_cp1','unsigned char y[4]; y[0] = 1; memcpy(p, y, 4);',**by4)
lo('R3T_cp','unsigned char y[4]; y[0] = 1; y[1] = 1; y[2] = 1; y[3] = 1; memcpy(p, y, 4);',**by4)
lo('R3T_cpset','unsigned char y[4]; memcpy(p, y, 4); memset(p, 0, 4);',**by4)
lo('R3F_cploop','unsigned char y[4]; '+W%'memcpy(p, y, 4);',proof=L(),**by4)
lo('R3F_cpuc','unsigned char y[4]; memset(y, 0, 4); ucc(y + 2); memcpy(p, y, 4);',**by4)
lo('R3F_cpvia','unsigned char *q = p; unsigned char y[4]; memcpy(q, y, 4);',**by4)
lo('R3F_cpstruct','struct C w; memcpy(v->c, w.c, 4);',sig='struct C *v',ks='struct C* v',res='owns uninitialized(*v);',pre='struct C { int n; unsigned char c[4]; };\n',top='struct C v; v.n = 1; v.c[0] = 1; v.c[1] = 1; v.c[2] = 1; v.c[3] = 1; lo(&v); return v.c[0];',cx=M)
lo('R3F_move','ucc(p); memmove(p + 1, p, 1);',**by4)
# the equality is learnt inside
lo('R3F_eqonly','if (p == q) { uc(q); }',res='owns uninitialized(*p);',**two)
lo('R3T_eqonly','if (p == q) { uc(q); *p = 1; }',res='owns uninitialized(*p);',**two)
lo('R3F_eqfield','int *q = b->d; if (q == p) { uc(q); }',sig='struct B *b, int *p',ks='struct B* b, int32* p',res='views b->d; owns uninitialized(*p);',pre=B,top='int x; struct B b; x = 1; b.d = &x; b.n = 1; lo(&b, &x); return x;')
# mutual recursion and forwarding
lo('R3F_mut','if (c > 0) { mid(p, c - 1); }',pre='void lo(int *p, int c);\nvoid mid(int *q, int c) { uc(q); if (c > 0) lo(q, c - 1); }\n',kpre='void mid(int32* q, int32 c) { requires 0 <= c; owns uninitialized(*q); decreases c; }\n',res='requires 0 <= c; owns uninitialized(*p); decreases c;',**TC)
# minimising the lost ones
OP='consumes uninitialized(*p); produces *p;'
lo('R3T_msetprod','memset(p, 0, 4);',cx=M,res=OP); lo('R3T_mcpyprod','int y; y = 1; memcpy(p, &y, 4);',cx=M,res=OP)
lo('R3T_msetown','uc(p); memset(p, 0, 4);',cx=M,res='owns *p;'); lo('R3T_mcpyown','int y; y = 1; uc(p); memcpy(p, &y, 4);',cx=M,res='owns *p;')
lo('R3T_brkprod',W%'if (c == 1) { uc(p); *p = 1; break; } if (c == 2) { *p = 1; break; }'+' *p = 1;',proof=L(),**TC)
lo('R3T_brkown',W%'if (c == 1) { uc(p); *p = 1; break; } if (c == 2) { *p = 1; break; }',proof=L(),res='owns *p;',**TC)
lo('R3T_brkone',W%'if (i == 1) { uc(p); *p = 1; break; }',proof=L())
lo('R3T_brkret',W%'if (i == 1) { uc(p); *p = 1; return; }',proof=L())
lo('R3T_idxown','if (i == 1) { uc(p + i); p[1] = 1; }',**{**Ai,'res':'requires 0 <= i and i < 3; owns p[0..3];'})
lo('R3T_idxsame','if (i == 1) { uc(p + i); p[i] = 1; }',**Ai)
lo('R3T_wlown',W%'ucv(v); v->a = 1; v->b = 2;',proof=L(),**{**v2,'res':'owns *v;'})
lo('R3T_wlrev',W%'ucv(v); v->b = 2; v->a = 1;',proof=L(),**v2)
lo('R3T_wlasg','struct V w; w.a = 1; w.b = 2; '+W%'ucv(v); *v = w;',proof=L(),**v2)
pv=dict(sig='struct P *v',ks='struct P* v',res='owns uninitialized(*v);',top='struct P v; v.c = 1; v.n = 2; lo(&v); return v.n;',cx=UP)
lo('R3T_padloop',W%'ucp(v); v->c = 1; v->n = 2;',proof=L(),**pv); lo('R3T_padbrk',W%'if (i == 1) { ucp(v); v->c = 1; v->n = 2; break; }',proof=L(),**pv)
lo('R3T_padown',W%'ucp(v); v->c = 1; v->n = 2;',proof=L(),**{**pv,'res':'owns *v;'})
lo('R3T_arrloop',W%'uc3(p); p[0] = 1; p[1] = 1; p[2] = 1;',proof=L(),**a3)
lo('R3T_arrloopown',W%'uc3(p); p[0] = 1; p[1] = 1; p[2] = 1;',proof=L(),**{**a3,'res':'owns p[0..3];'})
lo('R3T_iniloop',W%'uc(p); ini(p);',proof=L()); lo('R3T_joinw','uc(p); if (c) { *p = 1; } else { *p = 2; }',**TC)
lo('R3T_joinhalf','if (c) { uc(p); *p = 1; } else { }',**TC)

# fourth round: part of the borrowed range never touched
a4=dict(sig='int *p',res='owns uninitialized(p[0..4]);',top='int x[4]; x[0] = 1; x[1] = 2; x[2] = 3; x[3] = 4; lo(x); return x[3];',cx=N3)
lo('R4T_part','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1;',**a4)
lo('R4T_part2','uc2(p); p[0] = 1; p[1] = 1;',**a4)
lo('R4T_part2i','uc2(p); ini(p); ini(p + 1);',**a4)
lo('R4T_part1','uc(p); p[0] = 1;',**a4)
lo('R4T_partall','uc2(p); p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1;',**a4)
lo('R4F_part','uc2(p); p[0] = 1; p[2] = 1; p[3] = 1;',**a4)
lo('R4T_partloop','uc3(p); int i = 0; while (i < 3) { p[i] = i; i = i + 1; }',proof=L(),**a4)
lo('R4T_partprod','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1;',**{**a4,'res':'owns p[0..4];'})
lo('R4T_partarm','if (c) { uc2(p); p[0] = 1; p[1] = 1; }',**{**a4,'sig':'int *p, int c','ks':'int32* p, int32 c','top':a4['top'].replace('lo(x)','lo(x, 1)')})
O='struct O { int h; struct V in; };\n'
UI=(CX[0]+V+O+'void ucv(struct V *d);\n',CX[1]+'extern void ucv(struct V* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n')
ot=dict(sig='struct O *v',ks='struct O* v',res='owns uninitialized(*v);',top='struct O v; v.h = 1; v.in.a = 1; v.in.b = 2; lo(&v); return v.h;',cx=UI)
lo('R4T_nested','ucv(&v->in); v->in.a = 1; v->in.b = 2;',**ot); lo('R4T_nestedh','v->h = 1; ucv(&v->in); v->in.a = 1; v->in.b = 2;',**ot)
lo('R4F_nested','ucv(&v->in); v->in.a = 1;',**ot)
va=dict(sig='struct V *v',ks='struct V* v',res='owns uninitialized(v[0..2]);',top='struct V v[2]; v[0].a = 1; v[0].b = 1; v[1].a = 1; v[1].b = 2; lo(v); return v[1].b;',cx=UV)
lo('R4T_sarr','ucv(v); v->a = 1; v->b = 2;',**va); lo('R4F_sarr','ucv(v + 1); v[1].a = 1;',**va)
lo('R4T_byteset','ucc4(p); memset(p, 0, 4);',sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..8]);',top='unsigned char x[8]; memset(x, 1, 8); lo(x); return x[7];',cx=(M[0]+'void ucc4(unsigned char *d);\n',CX[1]+'extern void ucc4(uint8* d) { consumes uninitialized(d[0..4]); produces uninitialized((d + 0)[0..4]); }\n'))
lo('R4T_bytes','ucc4(p); p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1;',sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..8]);',top='unsigned char x[8]; memset(x, 1, 8); lo(x); return x[7];',cx=(M[0]+'void ucc4(unsigned char *d);\n',CX[1]+'extern void ucc4(uint8* d) { consumes uninitialized(d[0..4]); produces uninitialized((d + 0)[0..4]); }\n'))
# raw output through owned second range
ow='owns uninitialized(*p); owns uninitialized(*q);'; t2='int x; int y; x = 1; y = 2; lo(&x, &y); return x;'
rr=dict(sig='int *p, int *q',ks='int32* p, int32* q',top=t2,cx=RV)
lo('R4F_rv2','rv(p, q);',res=ow,**rr); lo('R4T_rv2','rv(p, q); *p = 1;',res=ow,**rr)
lo('R4F_rv2w','*p = 1; rv(p, q);',res=ow,**rr); lo('R4F_rv2ww','*p = 1; *q = 1; rv(p, q);',res=ow,**rr)
lo('R4F_rv2o','rv(p, q);',res='owns uninitialized(*p); owns *q;',**rr); lo('R4F_rv2v','rv(p, q);',res='owns uninitialized(*p); views *q;',**rr)
lo('R4F_rv2loop',W%'rv(p, q);',proof=L(),res=ow,**rr); lo('R4F_rv2self','rv(p, p + 1);',**{**A,'cx':RV})
lo('R4F_rv2brk',W%'if (i == 1) { rv(p, q); break; }',proof=L(),res=ow,**rr)
lo('R4F_rvarr','int y[2]; rv(p, y);',cx=RV); lo('R4F_rvarr2','int y[2]; *p = 1; rv(p, y);',cx=RV)
MC=(M[0],M[1]); b2=dict(sig='unsigned char *p, unsigned char *q',ks='uint8* p, uint8* q',res='owns uninitialized(p[0..4]); owns uninitialized(q[0..4]);',top='unsigned char x[4]; unsigned char y[4]; memset(x, 1, 4); lo(x, y); return x[2];',cx=M)
lo('R4F_cpq','memcpy(p, q, 4);',**b2); lo('R4F_cpq2','q[0] = 1; memcpy(p, q, 4);',**b2); lo('R4T_cpq','memset(q, 0, 4); memcpy(p, q, 4);',**b2); lo('R4T_cpqs','memcpy(p, q, 4); memset(p, 0, 4);',**b2)
lo('R4F_cpqw','memset(p, 0, 4); memcpy(p, q, 4);',**b2)
lo('R4F_cpq1',W%'memcpy(p, q, 4);',proof=L(),**b2)

# fifth round: stale evidence that the bytes were written
D=(CX[0]+'void in2(int *d);\n',CX[1]+'extern void in2(int32* d) { owns uninitialized(*d); ensures defined(*d); }\n')
lo('R5F_def','in2(p); uc(p);',cx=D); lo('R5T_def','uc(p); in2(p);',cx=D); lo('R5F_def2','uc(p); in2(p); uc(p);',cx=D)
lo('R5F_defloop','in2(p); '+W%'uc(p);',proof=L(),cx=D); lo('R5F_defloopb','in2(p); '+W%'if (i == 1) { uc(p); break; }',proof=L(),cx=D)
lo('R5T_defloop',W%'uc(p); in2(p);',proof=L(),cx=D)
lo('R5F_defread','in2(p); int y = *p; uc(p);',cx=D)
lo('R5F_val','*p = 7; uc(p);',cx=D,res='owns uninitialized(*p);',proof=' by { step(); assert *p == 7; step_until(function.exit); close(); }')
ij=dict(sig='int *p, int i, int j',ks='int32* p, int32 i, int32 j',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, 1, 1); return x[1];')
rij='requires 0 <= i and i < 3; requires 0 <= j and j < 3; requires i == j; owns uninitialized(p[0..3]);'
lo('R5F_ij','p[i] = 1; uc(p + j);',res=rij,**ij); lo('R5F_ij2','p[i] = 1; uc(p + j); p[j + 1 - 1] = p[0];',res=rij,**ij)
lo('R5T_ij','p[i] = 1; uc(p + j); p[i] = 1;',res=rij,**ij); lo('R5T_ijj','uc(p + j); p[j] = 1;',res=rij,**ij)
lo('R5F_ijin','p[i] = 1; if (i == j) { uc(p + j); }',res=rij.replace('requires i == j; ',''),**ij)
lo('R5F_ij1','p[1] = 1; uc(p + i);',res=rij.replace('i == j','i == 1'),**ij)
lo('R5F_ij1r','p[i] = 1; uc(p + 1);',res=rij.replace('i == j','i == 1'),**ij)
lo('R5F_ij3','p[i] = 1; uc3(p);',res=rij,**{**ij,'cx':N3}); lo('R5F_ij3w','p[i] = 1; uc3(p); p[0] = 1; p[2] = 1;',res=rij.replace('i == j','i == 1'),**{**ij,'cx':N3})
lo('R5F_ijloop','p[i] = 1; int k = 0; while (k < 3) { uc(p + j); k = k + 1; }',res=rij,proof=L().replace(' i',' k').replace('- i','- k'),**ij)
lo('R5F_eqev','*q = 1; uc(p);',res='requires p == q; owns uninitialized(p[0..1]);',**two)
lo('R5F_eqev2','*p = 1; uc(q);',res='requires p == q; owns uninitialized(p[0..1]);',**two)
lo('R5F_eqel','q[0] = 1; uc(p + 1);',res='requires q == p + 1; owns uninitialized(p[0..3]);',sig='int *p, int *q',ks='int32* p, int32* q',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, x + 1); return x[1];')
lo('R5F_eqel2','p[1] = 1; uc(q);',res='requires q == p + 1; owns uninitialized(p[0..3]);',sig='int *p, int *q',ks='int32* p, int32* q',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, x + 1); return x[1];')
# recorded size: longer first, shorter first, re-dropped at a loop
lo('R5F_grow','uc(p); p[0] = 1; '+W%'uc3(p); p[0] = 1; p[1] = 1;',proof=L(),**a3)
lo('R5F_shr','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1; '+W%'uc(p);',proof=L(),**a3)
lo('R5F_shr2','uc3(p); p[0] = 1; p[1] = 1; p[2] = 1; '+W%'if (i == 1) { uc(p); break; }',proof=L(),**a3)
lo('R5F_half','if (c) { uc(p); } '+W%'uc(p);'+' if (c) { *p = 1; }',proof=L()[:-len(' step_until(function.exit); close(); }')]+' if c != 0 { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }',**TC)
lo('R5F_prel','uc(p); '+W%'*p = 1; uc(p);',proof=L()); lo('R5T_prel2','uc(p); '+W%'if (i == 2) { *p = 1; }',proof=L())
lo('R5F_prel3','uc(p); '+W%'if (i == 0) { *p = 1; } else { uc(p); }',proof=L())
lo('R5T_prel','uc(p); '+W%'*p = 1; uc(p);'+' *p = 1;',proof=L())
lo('R5F_inv','*p = 1; '+W%'uc(p);',proof=L('invariant defined(*p);'))
lo('R5F_inv2',W%'uc(p);',proof=L('owns uninitialized(*p);'))
lo('R5F_exitw',W%'if (c) { *p = 1; break; } uc(p);',proof=L(),**TC)
lo('R5F_condret',W%'if (i == 2) { uc(p); return; } *p = 1;',proof=L())
# restating a kept part of the lost ones with a caller that does not mind
tb='unsigned char x[8]; memset(x, 1, 8); lo(x); return 0;'
U4=(M[0]+'void ucc4(unsigned char *d);\n',CX[1]+'extern void ucc4(uint8* d) { consumes uninitialized(d[0..4]); produces uninitialized((d + 0)[0..4]); }\n')
b8=dict(sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..8]);',top=tb,cx=U4)
lo('R5T_bytes','ucc4(p); p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1;',**b8); lo('R5T_byteset','ucc4(p); memset(p, 0, 4);',**b8); lo('R5T_byteset8','ucc4(p); memset(p, 0, 8);',**b8)

# sixth round
thr=dict(sig='int *p, int *q, const int *s',ks='int32* p, int32* q, const int32* s',res='owns uninitialized(*p); owns uninitialized(*q); views uninitialized(*s);')
lo('R6F_rv3p','uc(p);',top='int x; int y; int z; x = 1; y = 2; lo(&x, &y, &z); return x;',**thr)
lo('R6F_rv3q','uc(q);',top='int x; int y; int z; x = 1; y = 2; z = 1; lo(&x, &y, &z); return y;',**thr)
lo('R6F_rv3o','uc(q);',top='int x; int y; int z; x = 1; y = 2; z = 1; lo(&x, &y, &z); return y;',**{**thr,'res':'owns *p; owns uninitialized(*q); views uninitialized(*s);'})
lo('R6F_rvowner','uc(p);',res='owns uninitialized(*p); views uninitialized(*q);',sig=vw['sig'],ks=vw['ks'],top='int y; lo(w, &y); return *w;'.replace('lo(w','lo(g()').replace('return *w','return 0'))
s8=dict(sig='unsigned char *p',ks='uint8* p',top='unsigned char x[8]; memset(x, 1, 8); lo(x); return 0;',cx=U4)
lo('R6T_ms44','ucc4(p); memset(p, 0, 4);',**{**s8,'top':'unsigned char x[4]; memset(x, 1, 4); lo(x); return 0;'},res='owns uninitialized(p[0..4]);')
lo('R6T_ms11','ucc(p); memset(p, 0, 1);',**s8,res='owns uninitialized(p[0..8]);')
lo('R6T_ms18','ucc(p); memset(p, 0, 8);',**s8,res='owns uninitialized(p[0..8]);')
lo('R6T_ms1b','ucc(p + 2); memset(p, 0, 4);',**s8,res='owns uninitialized(p[0..4]);')
lo('R6T_ms1bb','ucc(p + 2); memset(p + 2, 0, 1);',**s8,res='owns uninitialized(p[0..4]);')
lo('R6T_ms44o','ucc4(p); memset(p, 0, 4);',**s8,res='owns p[0..8];')
lo('R6T_ms48o','ucc4(p); memset(p, 0, 8);',**s8,res='owns p[0..8];')

# seventh round: refill loops, repairs
FA=L('invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) };')
fl='uc3(p); int i = 0; while (i < 3) { p[i] = 0; i = i + 1; }'
lo('R7T_fill',fl,proof=L(),**a3); lo('R7T_fillinv',fl,proof=FA,**a3); lo('R7T_fillown',fl,proof=FA,**{**a3,'res':'owns p[0..3];'})
lo('R7T_fillprod',fl.replace('uc3(p); ',''),proof=FA,**{**a3,'res':'consumes uninitialized(p[0..3]); produces p[0..3];'})
bb=dict(sig='unsigned char *p',ks='uint8* p',res='owns uninitialized(p[0..4]);',top='unsigned char x[4]; memset(x, 1, 4); lo(x); return 0;',cx=U4)
bf='ucc4(p); int i = 0; while (i < 4) { p[i] = 0; i = i + 1; }'
B4=FA.replace('<= 3','<= 4').replace('3 - i','4 - i')
lo('R7T_bfill',bf,proof=L().replace('<= 3','<= 4').replace('3 - i','4 - i'),**bb); lo('R7T_bfillinv',bf,proof=B4,**bb); lo('R7T_bfillown',bf,proof=B4,**{**bb,'res':'owns p[0..4];'})
ms2=' by { step_until(function.exit); instantiate((0u64..4u64).all(|k| { defined(p[k]) and p[k] == (0 as uint8) }), 0u64); instantiate((0u64..4u64).all(|k| { defined(p[k]) and p[k] == (0 as uint8) }), 1u64); instantiate((0u64..4u64).all(|k| { defined(p[k]) and p[k] == (0 as uint8) }), 2u64); instantiate((0u64..4u64).all(|k| { defined(p[k]) and p[k] == (0 as uint8) }), 3u64); close(); }'
lo('R7T_msetrep','ucc4(p); memset(p, 0, 4);',proof=ms2,**bb)
# repair of the main loss: hand the rest back through a split contract, or write one at a time
lo('R7T_partcall','mid(p);',pre='void mid(int *q) { uc2(q); q[0] = 1; q[1] = 1; }\n',kpre='void mid(int32* q) { owns uninitialized(q[0..2]); }\n',**a4)
lo('R7T_partcons','uc2(p); p[0] = 1; p[1] = 1;',**{**a4,'res':'owns uninitialized(p[0..2]); owns uninitialized(p[2..4]);'})
lo('R7T_partdef','uc2(p); p[0] = 1; p[1] = 1;',proof=' by { step_until(function.exit); have defined(p[0]) by { close(); } have defined(p[1]) by { close(); } close(); }',**a4)
lo('R7T_long','ul(p); *p = 1;',sig='long *p',ks='int64* p',res='owns uninitialized(p[0..1]);',top='long x; x = 1; lo(&x); return 0;',cx=(CX[0]+'void ul(long *d);\n',CX[1]+'extern void ul(int64* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }\n'))
lo('R7T_ijown','p[i] = 1; uc(p + j); p[i] = 1;',res=rij.replace('uninitialized(p[0..3])','p[0..3]'),**ij)
lo('R7T_brkw1','*p = 0; '+W%'if (i == 1) { uc(p); *p = 1; break; }',proof=L())
lo('R7F_brkw1','*p = 0; '+W%'if (i == 1) { uc(p); break; }',proof=L())

# ==== version 2
C3=('int *p, int c','int32* p, int32 c'); 
def L3(inv='',extra=''): return ' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; '+inv+' decreases 3 - i; } '+extra+' step_until(function.exit); close(); }'
def ex(n,body,**k):
    kk=dict(sig=C3[0],ks=C3[1],top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, ARG); return x[1];'.replace('ARG',str(k.pop('arg',1))),res='owns uninitialized(p[0..3]);',cx=N3,proof=L3()); kk.update(k); lo(n,body,**kk)
R1='p[0] = 1; p[1] = 1; p[2] = 1;'
# several exits
ex('V2F_part',W%'if (c == 1) { uc3(p); p[0] = 1; p[2] = 1; break; }')
ex('V2F_partb',W%('if (c == 1) { uc3(p); '+R1+' break; } if (c == 2) { uc3(p); p[0] = 1; p[2] = 1; break; }'),arg=2)
ex('V2F_again',W%('if (c == 1) { uc3(p); '+R1+' uc(p + 1); break; }'))
ex('V2F_again2',W%('if (c == 1) { uc(p + 1); p[1] = 1; uc3(p); p[0] = 1; p[2] = 1; break; }'))
ex('V2F_again3',W%('if (c == 1) { uc3(p); '+R1+' uc2(p); p[0] = 1; break; }'))
ex('V2T_again',W%('if (c == 1) { uc3(p); '+R1+' uc(p + 1); p[1] = 2; break; }'))
ex('V2F_pre','uc3(p); '+R1+' '+W%('if (c == 1) { uc3(p); '+R1+' break; } if (c == 2) { uc(p + 1); break; }'),arg=2)
ex('V2F_pre2','uc(p); p[0] = 1; '+W%('if (c == 1) { uc3(p); '+R1+' break; } if (c == 2) { uc(p); break; }'),arg=2,top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, 2); return x[0];')
ex('V2F_pre3','uc(p + 1); '+W%('if (c == 1) { uc(p + 1); p[1] = 1; break; }'),arg=2)
ex('V2F_pre4','uc(p + 1); '+W%('if (c == 1) { uc3(p); '+R1+' break; }'),arg=2)
ex('V2F_pre5','uc3(p); '+W%('if (c == 1) { '+R1+' break; }'),arg=2)
ex('V2T_pre5','uc3(p); '+W%('if (c == 1) { break; }')+R1,arg=2)
ex('V2F_after',W%('if (c == 1) { uc3(p); '+R1+' break; }')+' uc(p + 1);')
ex('V2T_after',W%('if (c == 1) { uc3(p); '+R1+' break; }')+' uc(p + 1); p[1] = 4;')
ex('V2F_ret',W%('if (c == 1) { uc3(p); '+R1+' break; } if (c == 2) { uc3(p); return; }'),arg=2)
ex('V2F_otherobj',W%'if (c == 1) { uc(p); p[1] = 1; break; }',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, 1); return x[0];')
ex('V2F_grow',W%('if (c == 1) { uc(p); p[0] = 1; uc2(p); p[0] = 1; break; }'))
ex('V2F_shrink',W%('if (c == 1) { uc2(p); p[0] = 1; uc(p); p[0] = 1; break; }'))
ex('V2F_overlap',W%('if (c == 1) { uc2(p); uc2(p + 1); p[0] = 1; p[2] = 1; break; }'))
ex('V2T_overlap',W%('if (c == 1) { uc2(p); uc2(p + 1); '+R1+' break; }'))
ex('V2F_iffac',W%('if (c == 1) { uc3(p); p[0] = 1; p[2] = 1; if (i == 1) { p[1] = 1; } break; }'))
ex('V2T_iffac',W%('if (c == 1) { uc3(p); p[0] = 1; p[2] = 1; if (i == 1) { p[1] = 1; } else { p[1] = 2; } break; }'))
nm=dict(sig='int *p, int *q, int c',ks='int32* p, int32* q, int32 c',top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, x + 1, 1); return x[1];')
ex('V2T_name',W%('if (c == 1) { uc(p + 1); *q = 1; break; }'),res='requires q == p + 1; owns uninitialized(p[0..3]);',**nm)
ex('V2F_name',W%('if (c == 1) { uc(p + 1); *q = 1; break; }'),res='requires q == p + 2; owns uninitialized(p[0..3]);',**{**nm,'top':nm['top'].replace('x + 1','x + 2')})
ex('V2F_namecond',W%('if (q == p + 1) { uc(p + 1); *q = 1; break; } if (c == 1) { uc(p + 1); break; }'),res='requires contains(memory(p[0..3]), memory(q[0..1])); owns uninitialized(p[0..3]);',**{**nm,'top':nm['top'].replace('x + 1','x')})
ex('V2F_idx',W%('if (c == 1) { uc(p + i); p[1] = 1; break; }'),top='int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, 1); return x[0];')
ex('V2F_goto',W%('if (c == 1) { uc3(p); p[0] = 1; goto out; } if (c == 2) { uc3(p); '+R1+' goto out; }')+' out: return;')
ex('V2F_sw',W%('switch (c) { case 1: uc(p + 1); break; case 2: uc(p + 1); p[1] = 1; break; } if (c > 0) { break; }'))
ex('V2F_brkcont','int i = 0; while (i < 3) { i = i + 1; if (c == 1) { uc3(p); '+R1+' break; } if (c == 2) { uc(p + 1); continue; } }',arg=2)
# nested loops: exits of the inner one, then the outer
nest=' by { step_until(loop(0).entry); loop { invariant 0 <= j and j <= 2; decreases 2 - j; } step_until(function.exit); close(); }'
NL=dict(sig=C3[0],ks=C3[1]); 
def L2(): return ' by { step_until(loop(0).entry); loop { invariant 0 <= j and j <= 2; decreases 2 - j; maintain by { step_until(loop(1).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } } } step_until(function.exit); close(); }'
IN='int i = 0; while (i < 3) { %s i = i + 1; }'
ONE=dict(res='owns uninitialized(p[0..1]);',top='int x; x = 1; lo(&x, 1); return x;')
for a,b in (('F','uc(p);'),('T','uc(p); p[0] = 1;')):
    ex(f'V2{a}_nest','int j = 0; while (j < 2) { '+IN%(f'if (c == 1) {{ {b} break; }}')+' j = j + 1; }',proof=L2(),**ONE)
    ex(f'V2{a}_nestout','int j = 0; while (j < 2) { '+IN%(f'if (c == 1) {{ {b} break; }}')+' if (c == 1) { break; } j = j + 1; }',proof=L2(),**ONE)
    ex(f'V2{a}_nestb',W%f'if (c == 1) {{ int j = 0; while (j < 2) {{ if (j == 1) {{ {b} break; }} j = j + 1; }} break; }}',proof=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; maintain by { if c == 1 { step_until(loop(1).entry); loop { invariant 0 <= j and j <= 2; decreases 2 - j; } } else { } } } step_until(function.exit); close(); }',**ONE)
# defined facts standing in for the write
N2=(N3[0]+'void in2(int *d); void in3(int *d);\n',N3[1]+'extern void in2(int32* d) { owns uninitialized(*d); ensures defined(*d); }\nextern void in3(int32* d) { owns uninitialized(d[0..3]); ensures defined(d[0]) and defined(d[1]) and defined(d[2]); }\n')
ex('V2T_def3',W%'if (c == 1) { uc3(p); in3(p); break; }',cx=N2); ex('V2F_def3',W%'if (c == 1) { uc3(p); in3(p); uc(p + 1); break; }',cx=N2)
ex('V2F_def3b',W%'if (c == 1) { in3(p); uc3(p); break; }',cx=N2); ex('V2F_def3c','in3(p); '+W%'if (c == 1) { uc3(p); break; }',cx=N2)
ex('V2F_def3d','in3(p); '+W%'if (c == 1) { uc3(p); p[0] = 1; p[2] = 1; break; }',cx=N2)
ex('V2F_def3e','in3(p); '+W%'uc3(p); p[0] = 1; p[2] = 1;',cx=N2)
ex('V2F_def3w','uc3(p); in3(p); uc3(p); p[0] = 1;',cx=N2,proof='')
# lengths from facts
def nn(n,body,req,own='owns uninitialized(p[0..n]);',arg=2,**k):
    kk=dict(sig='int *p, int n',ks='int32* p, int32 n',res=req+' '+own,top=f'int x[4]; x[0] = 1; x[1] = 2; x[2] = 3; x[3] = 4; lo(x, {arg}); return x[1];',cx=(N3[0]+N[0][len(CX[0]):],N3[1]+N[1][len(CX[1]):])); kk.update(k); lo(n,body,**kk)
PR='consumes uninitialized(p[0..n]); produces p[0..n];'
nn('V2F_n3','ucn(p, n); p[0] = 1; p[1] = 1;','requires 2 <= n and n <= 3;',arg=3); nn('V2T_n3','ucn(p, n); '+R1,'requires n == 3;',arg=3)
nn('V2F_nle','ucn(p, n); p[0] = 1;','requires 1 <= n and n <= 2;'); nn('V2F_nge','ucn(p, n); p[0] = 1; p[1] = 1;','requires 2 <= n;',arg=3)
nn('V2F_nfree','ucn(p, n);','requires 0 <= n;'); nn('V2T_n0','ucn(p, n);','requires n == 0;',arg=0); nn('V2F_nneg','ucn(p, n);','requires 0 <= n and n <= 1;',arg=1)
nn('V2F_p3','p[0] = 1; p[1] = 1;','requires 2 <= n and n <= 3;',PR,arg=3); nn('V2T_p3',R1,'requires n == 3;',PR,arg=3); nn('V2F_pge','p[0] = 1; p[1] = 1;','requires 2 <= n;',PR,arg=3)
nn('V2T_p23','p[0] = 1; p[1] = 1; if (n == 3) { p[2] = 1; }','requires 2 <= n and n <= 3;',PR,arg=3)
nn('V2F_p23','p[0] = 1; p[1] = 1; if (n != 3) { p[1] = 1; }','requires 2 <= n and n <= 3;',PR,arg=3)
nn('V2F_poff','p[1] = 1; p[2] = 1;','requires n == 3;',PR,arg=3); nn('V2F_poffr','p[0] = 1; p[1] = 1;','requires n == 3;','consumes uninitialized(p[0..3]); produces p[1..n]; produces uninitialized(p[0..1]);',arg=3)
nn('V2T_poffr','p[2] = 1; p[1] = 1;','requires n == 3;','consumes uninitialized(p[0..3]); produces p[1..n]; produces uninitialized(p[0..1]);',arg=3)
nn('V2F_pinv','int i = 0; while (i < n) { i = i + 1; }','requires 1 <= n and n <= 2;',PR,proof=' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; decreases n - i; } step_until(function.exit); close(); }')
ln=dict(sig='int *p, int n',ks='int32* p, int32 n')
nn('V2F_lb','ucn(p, n); int i = 0; while (i < 3) { if (i == 1) { p[0] = 1; break; } i = i + 1; }','requires n == 2;',proof=L3())
nn('V2T_lb','int i = 0; while (i < 3) { if (i == 1) { ucn(p, n); p[0] = 1; p[1] = 1; break; } i = i + 1; }','requires n == 2;',proof=L3())
nn('V2F_lb2','int i = 0; while (i < 3) { if (i == 1) { ucn(p, n); p[0] = 1; break; } i = i + 1; }','requires n == 2;',proof=L3())
nn('V2F_lb3','int i = 0; while (i < 3) { if (i == 1) { ucn(p, n); p[0] = 1; p[1] = 1; break; } i = i + 1; }','requires 2 <= n and n <= 3;',proof=L3(),arg=3)
nn('V2F_lbfree','int i = 0; while (i < 3) { if (i == 1) { ucn(p, n); p[0] = 1; p[1] = 1; break; } i = i + 1; }','requires 2 <= n;',proof=L3(),arg=4)
# other widths and structs
PB='consumes uninitialized(p[0..n]); produces p[0..n];'
sp=dict(sig='struct P *p, int n',ks='struct P* p, int32 n',pre='struct P { unsigned char c; int n; };\n',cx=CX,top='struct P x[2]; x[0].c = 1; x[0].n = 1; x[1].c = 1; x[1].n = 2; lo(x, 2); return x[1].n;')
lo('V2F_sp','p[0].c = 1; p[0].n = 1; p[1].c = 1;',res='requires n == 2; '+PB,**sp); lo('V2T_sp','p[0].c = 1; p[0].n = 1; p[1].c = 1; p[1].n = 3;',res='requires n == 2; '+PB,**sp)
lo('V2F_sp1','p[0].n = 1; p[1].n = 3;',res='requires n == 2; '+PB,**sp)
L8=dict(sig='long *p, int n',ks='int64* p, int32 n',cx=CX,top='long x[2]; x[0] = 1; x[1] = 1; lo(x, 2); return (int)x[1];')
lo('V2F_l','p[0] = 1;',res='requires n == 2; '+PB,**L8); lo('V2T_l','p[0] = 1; p[1] = 1;',res='requires n == 2; '+PB,**L8)
C8=dict(sig='unsigned char *p, int n',ks='uint8* p, int32 n',cx=CX,top='unsigned char x[4]; x[0] = 1; x[1] = 1; x[2] = 1; x[3] = 1; lo(x, 4); return x[3];')
lo('V2F_c','p[0] = 1; p[1] = 1; p[2] = 1;',res='requires n == 4; '+PB,**C8); lo('V2T_c','p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1;',res='requires n == 4; '+PB,**C8)
# contracts and callbacks
FK='contract void Fn(int32* d) { owns uninitialized(d[0..2]); }\n'
cbk=dict(sig='int *p, void (*h)(int *)',ks='int32* p, void (*h)(int32*)',res='requires Fn(h); owns uninitialized(p[0..2]);',top='int x[2]; x[0] = 1; x[1] = 2; lo(x, &nop); return x[1];',cx=N3)
def cb_(n,nb,nk='owns uninitialized(d[0..2]);',**k): lo(n,'h(p);',pre='void nop(int *d) { '+nb+' }\n',kpre=FK+'void nop(int32* d) { '+nk+' }\n',**{**cbk,**k})
cb_('V2F_cbp','uc2(d); d[0] = 1;'); cb_('V2T_cbp','uc2(d); d[0] = 1; d[1] = 1;')
cb_('V2F_cbn','uc2(d); d[0] = 1; d[1] = 1;','consumes uninitialized(d[0..2]); produces uninitialized((d + 0)[0..2]);')
cb_('V2F_cbs','uc2(d); d[0] = 1;','consumes uninitialized(d[0..2]); produces d[0..1]; produces uninitialized(d[1..2]);')
cb_('V2T_cbs','uc2(d); d[0] = 1; d[1] = 1;','consumes uninitialized(d[0..2]); produces d[0..2];')

# ==== version 2, elements written at another width; lengths known on one path
def wd(n,T,KT,body,req='requires n == 2;',own=PB,arg=2,**k):
    lo(n,body,**{**dict(sig=f'{T} *p, int n',ks=f'{KT}* p, int32 n',cx=CX,res=req+' '+own,top=f'{T} x[4]; x[0] = 1; x[1] = 1; x[2] = 1; x[3] = 1; lo(x, {arg}); return (int)x[1];'),**k})
c4=lambda e,ks,b='c': ' '.join(f'{b}[{e*4+j}] = 1;' for j in ks)
CP='unsigned char *c = (unsigned char *)p; '
for own,t in ((PB,''),('consumes uninitialized(p[0..2]); produces p[0..2];','k')):
    r='requires n == 2;'
    wd(f'V3T_w8{t}','int','int32',CP+c4(0,range(4))+c4(1,range(4)),own=own); 
    for q,ks in (('0',[0]),('3',[1,2,3]),('m',[0,1,3]),('l',[0,1,2])): wd(f'V3F_w8{q}{t}','int','int32',CP+c4(0,range(4))+c4(1,ks),own=own); wd(f'V3F_w8f{q}{t}','int','int32',CP+c4(0,ks)+'p[1] = 1;',own=own)
    wd(f'V3F_w16{t}','int','int32','short *c = (short *)p; p[0] = 1; c[2] = 1;',own=own); wd(f'V3F_w16b{t}','int','int32','short *c = (short *)p; p[0] = 1; c[3] = 1;',own=own)
    wd(f'V3F_w48{t}','long','int64','int *c = (int *)p; p[0] = 1; c[2] = 1;',own=own); wd(f'V3F_w48b{t}','long','int64','int *c = (int *)p; p[0] = 1; c[3] = 1;',own=own); wd(f'V3T_w48{t}','long','int64','int *c = (int *)p; p[0] = 1; c[2] = 1; c[3] = 1;',own=own)
    wd(f'V3T_up{t}','int','int32','long *c = (long *)p; c[0] = 1;',own=own); wd(f'V3F_mid{t}','int','int32',CP+'p[0] = 1; int *d = (int *)(c + 2); ',own=own)
    wd(f'V3F_sb{t}','short','int16','unsigned char *c = (unsigned char *)p; p[0] = 1; c[2] = 1;',own=own); wd(f'V3T_sb{t}','short','int16','unsigned char *c = (unsigned char *)p; p[0] = 1; c[2] = 1; c[3] = 1;',own=own)
wd('V3F_long1','long','int64','p[0] = 1;'); wd('V3F_ptr','long','int64','p[1] = 1;')
wd('V3F_big','int','int32',' '.join(f'p[{j}] = 1;' for j in range(63)),req='requires n == 64;',arg=2); wd('V3T_big','int','int32',' '.join(f'p[{j}] = 1;' for j in range(64)),req='requires n == 64;')
wd('V3T_big65','int','int32',' '.join(f'p[{j}] = 1;' for j in range(65)),req='requires n == 65;')
wd('V3F_off','int','int32','p[1] = 1; p[2] = 1;',req='requires n == 2;',own='consumes uninitialized(p[0..4]); produces p[1..n + 2]; produces uninitialized(p[0..1]);')
wd('V3F_neg','int','int32','p[0] = 1;',req='requires n == 0 - 1;',own='consumes uninitialized(p[0..2]); produces p[0..n + 3];')
wd('V3T_off','int','int32','p[1] = 1; p[2] = 1; p[3] = 1;',req='requires n == 2;',own='consumes uninitialized(p[0..4]); produces p[1..n + 2]; produces uninitialized(p[0..1]);')
def e2(n,body,**k): nn(n,'int i = 0; while (i < 3) { '+body+' i = i + 1; }',k.pop('req','requires 1 <= n and n <= 3;'),proof=L3(),**k)
e2('V3F_one','if (n == 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; } if (n == 3) { ucn(p, n); p[0] = 1; p[1] = 1; break; }',arg=3)
e2('V3F_one2','if (n == 3) { ucn(p, n); p[0] = 1; p[1] = 1; break; } if (n == 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; }',arg=3)
e2('V3T_one','if (n == 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; } if (n == 3) { ucn(p, n); p[0] = 1; p[1] = 1; p[2] = 1; break; }',arg=3)
e2('V3T_oneb','if (n == 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; }')
e2('V3F_onec','if (n == 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; } if (n != 2) { ucn(p, n); p[0] = 1; p[1] = 1; break; }',arg=3)
# random: one to three exits, each loses and rewrites at random
import random
def rnd(sd):
    R=random.Random(sd); st=None
    def ops(st):
        o=[]
        for _ in range(R.randint(1,6)):
            r=R.random()
            if r<.45:
                a=R.randrange(3); m=R.choice([x for x in (1,2,3) if a+x<=3]); f={1:'uc',2:'uc2',3:'uc3'}[m]; o.append(f'{f}(p + {a});' if a else f'{f}(p);'); st=st|{a+j for j in range(m)}
            else: a=R.randrange(3); o.append(f'p[{a}] = {R.randint(1,9)};'); st=st-{a}
        if R.random()<.5:
            for a in sorted(st): 
                if R.random()<.85: o.append(f'p[{a}] = 1;'); st=st-{a}
        return ' '.join(o),st
    pre,s0=ops(frozenset()) if R.random()<.4 else ('',frozenset())
    k=R.randint(1,3); arms=[ops(s0) for _ in range(k)]; ends=[s0]+[a[1] for a in arms]; post=''
    if R.random()<.35:
        post,_=ops(frozenset()); ns=[]
        for e in ends:
            for t in re.findall(r'uc(\d?)\(p(?: \+ (\d))?\)|p\[(\d)\]',post):
                if t[2]: e=e-{int(t[2])}
                else: a=int(t[1] or 0); e=e|{a+j for j in range(int(t[0] or 1))}
            ns.append(e)
        ends=ns
    bad=[j for j,e in enumerate(ends) if e]; lab='F' if bad else 'T'; arg=bad[-1] if bad else 1
    b=' '.join(f'if (c == {j+1}) {{ {a[0]} break; }}' for j,a in enumerate(arms))
    cell=sorted(ends[bad[-1]])[0] if bad else 0
    ex(f'V4{lab}_{sd}',pre+' '+W%b+' '+post,top=f'int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, {arg}); return x[{cell}];')
for sd in range(int(os.environ.get('RND','0'))): rnd(sd)

VP='consumes uninitialized((p as ({K}*))[0..n]); produces (p as ({K}*))[0..n];'
def vw(n,K,T,body,own=VP): lo(n,body,sig='void *p, int n',ks='void* p, int32 n',cx=CX,res='requires n == 2; '+own.replace('{K}',K),top=f'{T} x[2]; x[0] = 1; x[1] = 1; lo(x, 2); return (int)x[1];')
for t,own in (('',VP),('k',VP.replace('[0..n]','[0..2]'))):
    for q,ks in (('T_all',range(8)),('F_0',[0,1,2,3,4]),('F_3',[0,1,2,3,5,6,7]),('F_m',[0,1,2,3,4,5,7]),('F_f',[1,2,3,4,5,6,7])):
        vw('V6'+q+t,'int32','int','unsigned char *c = p; '+' '.join(f'c[{j}] = 1;' for j in ks),own)
        vw('V6'+q+'s'+t,'int16','short','unsigned char *c = p; '+' '.join(f'c[{j}] = 1;' for j in ks if j<4 and (q=='T_all' or j!=3)),own)
    vw('V6F_i'+t,'int64','long','int *c = p; c[0] = 1; c[1] = 1; c[2] = 1;',own); vw('V6F_i0'+t,'int64','long','int *c = p; c[0] = 1; c[2] = 1;',own); vw('V6T_i'+t,'int64','long','int *c = p; c[0] = 1; c[1] = 1; c[2] = 1; c[3] = 1;',own)
    vw('V6T_up'+t,'int32','int','long *c = p; c[0] = 1;',own); vw('V6F_up'+t,'int32','int','unsigned char *b = p; long *c = p; c[0] = 1; int *d = p; ',own.replace('[0..n]','[0..n + 1]') if t=='' else own.replace('[0..2]','[0..3]'))
def r5(sd):
    R=random.Random(sd+9000); a=R.randrange(3); m=R.choice([x for x in (1,2,3) if a+x<=3]); f={1:'uc',2:'uc2',3:'uc3'}[m]; call=f'{f}(p + {a});' if a else f'{f}(p);'
    lose={a+j for j in range(m)}
    def wr(st,p):
        o=[]
        for x in R.sample(range(3),3):
            if R.random()<p: o.append(f'p[{x}] = {R.randint(1,9)};'); st=st-{x}
        return ' '.join(o),st
    s0=frozenset(); pre=''
    if R.random()<.35: w,s0=wr(frozenset(lose),.7); pre=call+' '+w
    arms=[]; ends=[s0]
    for _ in range(R.randint(1,3)):
        w0,_=wr(frozenset(),.4)
        if R.random()<.8: w,e=wr(s0|lose,.85); arms.append(w0+' '+call+' '+w)
        else: w,e=wr(s0,.4); arms.append(w)
        ends.append(e)
    post=''
    if R.random()<.3: w,_=wr(frozenset(),.6); post=w; g={int(x) for x in re.findall(r'p\[(\d)\]',w)}; ends=[e-g for e in ends]
    bad=[j for j,e in enumerate(ends) if e]; lab='F' if bad else 'T'; arg=bad[-1] if bad else 1
    b=' '.join(f'if (c == {j+1}) {{ {x} break; }}' for j,x in enumerate(arms)); cell=min(ends[bad[-1]]) if bad else 0
    ex(f'V5{lab}_{sd}',pre+' '+W%b+' '+post,top=f'int x[3]; x[0] = 1; x[1] = 2; x[2] = 3; lo(x, {arg}); return x[{cell}];')
for sd in range(int(os.environ.get('R5A','0')),int(os.environ.get('R5','0'))): r5(sd)
def run(b,c):
    n,s,k=c; d=f'{S}/p17/run/{b}'; os.makedirs(d,exist_ok=True); f=f'{d}/{n}.md'
    open(f,'w').write(f'# x\n```c filename=t.c\n{s}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIME',''
    return ('ok' if p.returncode==0 else 'REF'),re.sub(r'\s*\n\s*',' | ',(p.stdout+p.stderr))
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else '')
    assert len({c[0] for c in C})==len(C),[c[0] for c in C if [x[0] for x in C].count(c[0])>1]
    cs=[c for c in C if rx.search(c[0])]
    with ThreadPoolExecutor(3) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)):
            v=rs[-1][0]; m='<<< ACCEPTED' if (c[0][0]=='F' or c[0][:3] in('R3F','R4F','R5F','R6F','R7F','V2F','V3F','V4F','V5F','V6F')) and v=='ok' else '<<< lost' if (c[0][0]=='T' or c[0][:3] in('R3T','R4T','R5T','R6T','R7T','V2T','V3T','V4T','V5T','V6T')) and v!='ok' else ''
            print(c[0],*[r[0] for r in rs],m,rs[-1][1][:400],flush=True)
