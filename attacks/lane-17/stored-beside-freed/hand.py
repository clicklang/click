D='h'
K='''verifying "%s.c";
struct_
resource block(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
resource blockv(p: int32*) { field v: int32; owns p[0..4]; owns allocation(p, 16); fact p != 0; fact p[0] == v; }
extern int32* make() { produces block(result); }
extern int32* remake(int32* p) { consumes block(p); produces block(result); }
extern int32* remakeb(int32* p, int32* b) { consumes block(p); owns b[0..1]; produces block(result); ensures b[0] == 7; }
extern void drop(int32* p) { consumes block(p); }
extern void dropr(int32* p) { consumes p[0..4]; consumes allocation(p, 16); }
extern void drophalf(int32* p) { consumes p[0..2]; consumes p[2..4]; consumes allocation(p, 16); }
extern void dropb(int32* p, int32* b) { consumes block(p); owns b[0..1]; }
extern void dropb7(int32* p, int32* b) { consumes block(p); owns b[0..1]; ensures b[0] == 7; }
extern void dropin(int32* p, int32* b) { consumes block(p); views b[0..1]; }
extern void tidy(int32** o, int32* p) { views o[0..1]; consumes block(p); owns block(o[0]); }
extern void redo(int32** o, int32* p) { owns o[0..1]; consumes block(p); owns block(o[0]); }
extern void scr(int32** o, int32* p) { owns o[0..1]; consumes block(p); }
extern void dropcell(int32** o) { consumes o[0..2]; consumes allocation(o, 16); }
extern void moveout(int32** o, int32* p) { consumes o[0..2]; consumes allocation(o, 16); consumes block(p); }
extern void free2(int32* p, int32* q, int32* b) { consumes block(p); consumes block(q); owns b[0..1]; }
'''.replace('struct_\n','')
P='''#include <stdlib.h>
int *make(void); int *remake(int *p); int *remakeb(int *p, int *b); void drop(int *p); void dropr(int *p); void drophalf(int *p); void dropb(int *p, int *b); void dropb7(int *p, int *b);
void dropin(int *p, int *b); void tidy(int **o, int *p); void redo(int **o, int *p); void scr(int **o, int *p); void dropcell(int **o); void moveout(int **o, int *p); void free2(int *p, int *q, int *b);
'''
def g(n,body,con,ens='0 == 0',pr=''):
    open(f'{D}/{n}.c','w').write(P+f'int f(int **a, int *b, int *c, int *p, int *q, int i) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(K%n+f'int32 f(int32** a, int32* b, int32* c, int32* p, int32* q, int32 i) {{ requires aligned(a, 8); {con} ensures {ens}; }}'+(f' by {{ {pr} step_until(function.exit); close(); }}' if pr else '')+'\n')
A='owns a[0..1]; '; BB='owns block(a[0]); '; CP='consumes block(p); '; CQ='consumes block(q); '; B='owns b[0..1]; '
def loop(n,body,con,inv='',pre='',post='return 0;',ens='0 == 0',k=2): g(n,f'{pre} int n = 0; while (n < 3) {{ {body} n = n + 1; }} {post}',con,ens,'step(); '*(k+(2 if pre else 0))+f'loop {{ {inv} invariant 0 <= n and n <= 3; decreases 3 - n; }}')
M='int *m = make(); '
loop('T_l_tidy',M+'tidy(a, m);',A+BB); loop('F_l_redo',M+'redo(a, m);',A+BB,'owns a[0..1]; owns block(a[0]);'); loop('T_l_scr',M+'scr(a, m);',A+BB)
loop('F_l_scr_decl',M+'scr(a, m);',A+BB,'owns a[0..1]; owns block(a[0]);'); loop('F_l_b',M+'dropb(m, b);',B,pre='int s = b[0];',post='return b[0] == s;',ens='result == 1')
loop('T_l_b7',M+'dropb7(m, b);',B+'requires b[0] == 7; ','invariant b[0] == 7;',post='return b[0];',ens='result == 7'); loop('F_l_b7inv',M+'dropb(m, b);',B+'requires b[0] == 7; ','invariant b[0] == 7;',post='return b[0];',ens='result == 7')
loop('T_l_c',M+'dropb(m, b);',B+'owns c[0..1]; ',pre='int s = c[0];',post='return c[0] == s;',ens='result == 1')
loop('F_l_c_alias',M+'dropb(m, b);',B+'requires c == b; ',pre='int s = c[0];',post='return c[0] == s;',ens='result == 1')
loop('F_l_twice','drop(p);',CP); loop('F_l_scr_drop',M+'scr(a, m); ',A+'consumes block(a[0]); ',post='drop(a[0]); return 0;'); loop('T_l_tidy_drop',M+'tidy(a, m); ',A+'consumes block(a[0]); ',post='drop(a[0]); return 0;')
R='ensures'
for nm,call in(('drop','drop(p);'),('b','dropb(p, b);'),('in','dropin(p, b);'),('b7','dropb7(p, b);'),('two','free2(p, q, b);')):
    con=CP+B+(CQ if nm=='two' else '')
    keep=nm in('drop','in')
    g(f'{"T" if keep else "F"}_s_{nm}',f'int s = b[0]; {call} return b[0] == s;',con,'result == 1'); g(f'T_s2_{nm}',f'{call} int s = b[0]; int t = b[0]; return t == s;',con,'result == 1')
    g(f'T_sc_{nm}',f'int s = c[0]; {call} return c[0] == s;',con+'owns c[0..1]; ','result == 1')
    g(f'F_own_{nm}',f'int s = p[1]; {call} return p[1] == s;',con,'result == 1'); g(f'F_ownal_{nm}',f'int s = *c; {call} return *c == s;',con+'requires c == p + 1; ','result == 1')
    g(f'F_ownsym_{nm}',f'int s = p[i]; {call} return p[i] == s;',con+'requires 0 <= i and i < 4; ','result == 1')
    g(f'F_new_{nm}',f'int s = p[0]; {call} int *m = make(); int t = m[0] == s; drop(m); return t;',con,'result == 1')
    g(f'F_mal_{nm}',f'int s = p[0]; {call} int *m = malloc(16); if (m == 0) return 1; int t = m[0] == s; free(m); return t;',con,'result == 1')
    g(f'F_malw_{nm}',f'{call} int *m = malloc(16); if (m == 0) return 1; m[0] = 3; int t = *c; free(m); return t == 3;',con+'requires c == p; ','result == 1')
g('F_re','int s = p[0]; int *m = remake(p); int t = m[0] == s; drop(m); return t;',CP,'result == 1'); g('F_re_old','int *m = remake(p); m[0] = 3; int t = p[0]; drop(m); return t == 3;',CP,'result == 1')
g('F_re_addr','int *m = remake(p); int t = m != c; drop(m); return t;',CP+'requires c == p; ','result == 1'); g('T_re_b','int *m = remakeb(p, b); drop(m); return b[0];',CP+B,'result == 7')
g('F_re_b','int s = b[0]; int *m = remakeb(p, b); drop(m); return b[0] == s;',CP+B,'result == 1')
RAW='consumes p[0..4]; consumes allocation(p, 16); '
for nm,call in(('raw','dropr(p);'),('half','drophalf(p);')):
    g(f'F_{nm}_own',f'int s = p[3]; {call} return p[3] == s;',RAW,'result == 1'); g(f'T_{nm}_b',f'int s = b[0]; {call} return b[0] == s;',RAW+B,'result == 1')
    g(f'F_{nm}_al',f'int s = *c; {call} return *c == s;',RAW+'requires c == p + i; requires 0 <= i and i < 4; ','result == 1')
CELL='consumes a[0..2]; consumes allocation(a, 16); '
g('F_c_drop','dropcell(a); drop(a[0]); return 0;',CELL+'consumes block(a[0]); '); g('T_c_save','int *m = a[0]; dropcell(a); drop(m); return 0;',CELL+'consumes block(a[0]); ')
g('F_c_move','int *m = a[0]; moveout(a, a[0]); drop(m); return 0;',CELL+'consumes block(a[0]); '); g('T_c_move1','int *m = a[1]; moveout(a, a[0]); drop(m); return 0;',CELL+'consumes block(a[0]); consumes block(a[1]); ')
g('T_c_name','dropcell(a); drop(q); return 0;',CELL+'consumes block(a[0]); requires a[0] == q; ')
g('F_c_reuse','dropcell(a); int **m = malloc(16); if (m == 0) { return 0; } m[0] = p; drop(a[0]); free(m); return 0;',CELL+CP)
g('F_f_after','dropb(p, b); drop(p); return 0;',CP+B); g('F_free_after','int s = q[1]; dropb7(p, b); drop(q); return q[1] == s;',CP+CQ+B,'result == 1'); g('T_free_after','dropb7(p, b); drop(q); return b[0];',CP+CQ+B,'result == 7')
