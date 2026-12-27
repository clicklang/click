"""A callee that borrows `uninitialized` memory its caller may have written must not leave it less written."""
D='o'
H='''verifying "%s.c";
resource box(p: uint8*) { owns p[0..1]; }
resource ub(p: uint8*) { owns uninitialized(p[0..1]); }
resource wu(p: uint8*) { owns ub(p); }
resource ub4(p: uint8*) { owns uninitialized(p[0..4]); }
resource it(p: uint8*, n: int32) { forall (k: int32) where 0 <= k and k < n { owns p[k..k + 1]; } }
extern void un(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void tk(uint8* p) { consumes uninitialized(p[0..1]); }
extern void gv(uint8* p) { produces uninitialized(p[0..1]); }
extern void ubb(uint8* p) { consumes box(p); produces ub(p); }
extern void tkb(uint8* p) { consumes ub(p); }
extern void gvb(uint8* p) { produces ub(p); }
extern void oub(uint8* p) { owns ub(p); }
extern void lu(uint8* p) { owns uninitialized(p[0..1]); }
extern void lw(uint8* p) { owns p[0..1]; }
extern void st(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
extern void lub(uint8* p) { owns box(p); }
'''
P='#include <string.h>\n#include <stdlib.h>\n'+''.join(f'void {x}(unsigned char *p); ' for x in 'un tk gv ubb tkb gvb oub lu lw st lub'.split())+'\n'
def g(n,body,con,pr=None,ret='void',extra='',hx=''):
    open(f'{D}/{n}.c','w').write(P+extra+f'{"int" if ret=="int32" else ret} f(unsigned char *p, unsigned char *q, int c, int n) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(H%n+hx+f'{ret} f(uint8* p, uint8* q, int32 c, int32 n) {{ {con} ensures 0 == 0; }}'+(f' by {{ {pr} step_until(function.exit); close(); }}' if pr is not None else '')+'\n')
O='owns uninitialized(p[0..4]); '; Q='consumes uninitialized(q[0..4]); '
g('T_id','lu(p);',O); g('T_st','p[1] = 2;',O); g('F_cp','memcpy(p, q, 1);',O+Q); g('F_cp2','memcpy(p, q, 4); p[0] = 1; p[1] = 1; p[2] = 1;',O+Q); g('T_cp2','memcpy(p, q, 4); p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1;',O+Q); g('F_uu','tk(p + 1); gv(p + 1);',O); g('T_uu','tk(p + 1); gv(p + 1); p[1] = 1;',O); g('F_stun','p[0] = 1; un(p);',O); g('T_stun','p[0] = 1; un(p); p[0] = 1;',O); g('F_loc','unsigned char b[4]; memcpy(p, b, 4);',O); g('F_loc1','unsigned char b[4]; b[0] = 1; memcpy(p, b, 4);',O); g('F_mov','memmove(p, p + 1, 3);',O); g('F_mal','unsigned char *m = malloc(4); if (m == 0) return; memcpy(p, m, 4); free(m);',O)
g('F_ifcp','if (c) { memcpy(p, q, 1); }',O+Q); g('F_ifuu','if (c) { tk(p); gv(p); } else { p[0] = 1; }',O); g('F_uuif','tk(p); gv(p); if (c) { p[0] = 1; }',O); g('T_uuif','tk(p); gv(p); if (c) { p[0] = 1; } else { p[0] = 2; }',O); g('F_early','tk(p); gv(p); if (c) { return; } p[0] = 1;',O); g('F_wrong','tk(p + 1); gv(p + 1); p[2] = 1;',O); g('F_sym','tk(p + n); gv(p + n); p[c] = 1;',O+'requires 0 <= n and n < 4 and 0 <= c and c < 4; '); g('T_sym','tk(p + n); gv(p + n); p[n] = 1;',O+'requires 0 <= n and n < 4; '); g('T_sym2','memcpy(p + n, q, 1); p[n] = 1;',O+Q+'requires 0 <= n and n < 4; ')
g('F_wif','int i = 0; while (i < 4) { tk(p + i); gv(p + i); i = i + 1; }',O,'step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; }'); g('F_wif1','int i = 0; while (i < 4) { tk(p); gv(p); i = i + 1; } if (c) { p[0] = 1; }',O,'step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; }'); g('F_wcp','int i = 0; while (i < 4) { memcpy(p + i, q + i, 1); i = i + 1; }',O+Q,'step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; }'); g('F_wbrk','int i = 0; while (i < 4) { tk(p); gv(p); if (c) { break; } p[0] = 1; i = i + 1; }',O,'step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; }'); g('F_wown','int i = 0; while (i < 4) { tk(p); gv(p); i = i + 1; }',O,'step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; owns uninitialized(p[0..4]); }')
g('F_f1','tkb(p); gvb(p);',O,'fold(ub(p)); step(); step(); unfold(ub(p));'); g('T_f1','oub(p);',O,'fold(ub(p)); step(); unfold(ub(p));'); g('F_f2','tk(p); gv(p);',O,'step(); fold(ub4(p)); unfold(ub4(p));'); g('F_f3','lu(p + 1); tk(p); gv(p);',O,'with (ub4(p)) { step(); step(); step(); }' ) if 0 else None
R='owns ub(p); '
g('V_r1','tkb(p); gvb(p);',R); g('T_r1','oub(p);',R); g('V_r2','tk(p); gv(p);',R,'unfold(ub(p)); step(); step(); fold(ub(p));'); g('V_r3','tk(p); gv(p);',R,'with (ub(p)) { step(); step(); }'); g('T_r3','lu(p);',R,'with (ub(p)) { step(); }'); g('T_r4','tk(p); gv(p); p[0] = 1;',R,'with (ub(p)) { step(); step(); step(); }'); g('F_r5','memcpy(p, q, 1);',R+Q,'with (ub(p)) { step(); }'); g('V_r6','tk(p); gv(p);','owns wu(p); ','unfold(wu(p)); unfold(ub(p)); step(); step(); fold(ub(p)); fold(wu(p));'); g('V_r7','tkb(p); gvb(p);','owns wu(p); ','with (wu(p)) { step(); step(); }'); g('T_r7','oub(p);','owns wu(p); ','with (wu(p)) { step(); }')
g('F_r8','tkb(p + 1); gvb(p + 1);','owns uninitialized(p[0..4]); ','fold(ub(p + 1)); step(); step(); unfold(ub(p + 1));'); g('V_r9','p[0] = 1; tkb(p); gvb(p);',R,'unfold(ub(p)); step(); fold(ub(p)); step(); step();'); g('V_r10','p[0] = 1; ubb(p);',R,'unfold(ub(p)); step(); fold(box(p)); step(); step();')
# two clauses, one borrowed and one consumed; aliases
g('F_al','tk(q); gv(q);','owns uninitialized(p[0..4]); requires q == p + 1; '); g('F_split','tk(p + 3); gv(p + 3);','owns uninitialized(p[0..2]); owns uninitialized(p[2..4]); '); g('F_mix','tk(p + 3); gv(p + 3); p[3] = 1; tk(p + 2); gv(p + 2);','owns p[0..2]; owns uninitialized(p[2..4]); '); g('T_mix','tk(p + 3); gv(p + 3); p[3] = 1;','owns p[0..2]; owns uninitialized(p[2..4]); ')
g('T_cons','tk(p); gv(p);','consumes uninitialized(p[0..4]); produces uninitialized(p[0..4]); '); g('F_own','un(p);','owns p[0..4]; '); g('F_ownif','if (c) { un(p + 1); }','owns p[0..4]; '); g('F_ownm','memcpy(p, q, 2);','owns p[0..4]; '+Q); g('F_prod','p[0] = 1; p[1] = 1; p[2] = 1;',O.replace('owns','consumes')+'produces p[0..4]; '); g('F_prodif','p[0] = 1; p[1] = 1; p[2] = 1; if (c) { p[3] = 1; }',O.replace('owns','consumes')+'produces p[0..4]; '); g('F_prodl','unsigned char b[4]; b[0] = 1; memcpy(p, b, 4);',O.replace('owns','consumes')+'produces p[0..4]; ')
# iterated
I='consumes it(p, n); requires 1 <= n and n <= 4; '
g('F_it1','un(p); return;',I.replace('consumes','owns'),'unfold(it(p, n)); step(); fold(it(p, n));'); g('T_it1','lw(p); return;',I.replace('consumes','owns'),'unfold(it(p, n)); step(); fold(it(p, n));'); g('F_it2','ubb(p); int r = p[0]; return;',I,'unfold(it(p, n)); step(); unfold(ub(p));')
# two-function programs: the callee is verified too
CB='void g(unsigned char *p, unsigned char *q) { %s }\n'; CK='void g(uint8* p, uint8* q) { owns uninitialized(p[0..1]); consumes uninitialized(q[0..1]); ensures 0 == 0; } by { step_until(function.exit); close(); }\n'
g('F_g','unsigned char x; x = 1; unsigned char y; g(&x, &y); return x;','ensures result == 1; ',ret='int32',extra=CB%'memcpy(p, q, 1);',hx=CK); g('F_gr','unsigned char x; x = 1; unsigned char y; g(&x, &y); return x;','ensures result == 1; ',ret='int32',extra=CB%'p[0] = 5;',hx=CK); g('T_gr','unsigned char x; x = 1; unsigned char y; g(&x, &y); return x;','',ret='int32',extra=CB%'p[0] = 5;',hx=CK)
