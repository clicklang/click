"""A callee that borrows `uninitialized` memory its caller may have written must not leave it less written."""
D='c'
H='''verifying "%s.c";
resource mx(p: uint8*) { owns p[0..1]; owns uninitialized(p[1..2]); }
resource vb(p: uint8*) { field v: uint8; owns uninitialized(p[0..1]); }
resource ibu(p: int32*) { owns uninitialized(p[0..1]); }
extern void omx(uint8* p) { owns mx(p); }
extern void owu(uint8* p) { owns wu(p); }
extern void ou4(uint8* p) { owns ub4(p); }
extern void oib(int32* p) { owns ibu(p); }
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
P='#include <string.h>\n#include <stdlib.h>\n'+''.join(f'void {x}(unsigned char *p); ' for x in 'omx owu ou4 un tk gv ubb tkb gvb oub lu lw st lub'.split())+' void oib(int *p);\n'
def g(n,body,con,pr=None,ret='void',extra='',hx=''):
    open(f'{D}/{n}.c','w').write(P+extra+f'{"int" if ret=="int32" else ret} f(unsigned char *p, unsigned char *q, int c, int n) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(H%n+hx+f'{ret} f(uint8* p, uint8* q, int32 c, int32 n) {{ {con} ensures 0 == 0; }}'+(f' by {{ {pr} step_until(function.exit); close(); }}' if pr is not None else '')+'\n')

R=' return p[0];'; OW='owns p[0..4]; '; CW='consumes p[0..4]; '
def h(n,body,con,pr=None): g(n,body,con,pr,ret='int32')
h('F_base','oub(p);'+R,CW,'fold(ub(p)); step(); unfold(ub(p));')
h('F_store','p[0] = 1; oub(p);'+R,'consumes uninitialized(p[0..4]); ','step(); fold(ub(p)); step(); unfold(ub(p));')
h('F_wu','owu(p);'+R,CW,'fold(ub(p)); fold(wu(p)); step(); unfold(wu(p)); unfold(ub(p));')
h('F_ub4','ou4(p);'+R,CW,'fold(ub4(p)); step(); unfold(ub4(p));')
h('F_mx','omx(p); return p[1];',CW,'fold(mx(p)); step(); unfold(mx(p));'); h('T_mx','omx(p); return p[0];',CW,'fold(mx(p)); step(); unfold(mx(p));')
h('F_gv','tkb(p); gvb(p);'+R,CW,'fold(ub(p)); step(); step(); unfold(ub(p));'); h('F_gv2','tk(p); gv(p);'+R,CW,'')
h('F_ret','oub(p); return 0;',OW,'fold(ub(p)); step(); unfold(ub(p));'); h('F_lend','oub(p); lw(p); return 0;',CW,'fold(ub(p)); step(); unfold(ub(p));'); h('F_box','oub(p); lub(p); return 0;',CW,'fold(ub(p)); step(); unfold(ub(p)); fold(box(p));')
h('F_def','oub(p); return 0;',CW,'fold(ub(p)); step(); unfold(ub(p)); have defined(p[0]) by close();')
h('F_haveb','oub(p);'+R,CW,'have defined(p[0]) by close(); fold(ub(p)); step(); unfold(ub(p));'); h('F_eq','oub(p);'+R,CW+'requires p[0] == 1; ','fold(ub(p)); step(); unfold(ub(p));'); h('F_old','oub(p); return 0;',CW,'fold(ub(p)); step(); unfold(ub(p)); have p[0] == p[0] by close(); have defined(p[0]) by close();')
h('F_if','if (c) { oub(p); }'+R,CW,'branch { true => { fold(ub(p)); step(); unfold(ub(p)); } false => {} }'); h('F_if2','if (c) { oub(p); }'+R,CW,'fold(ub(p)); branch { true => { step(); } false => {} } unfold(ub(p));'); h('T_if3','if (c) { oub(p); p[0] = 1; }'+R,CW,'branch { true => { fold(ub(p)); step(); unfold(ub(p)); step(); } false => {} }')
L='int i = 0; while (i < 3) { i = i + 1; %s } '; PL='step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; %s maintain by { step(); %s } } '
h('F_l1',L%'oub(p);'+R,CW,PL%('','fold(ub(p)); step(); unfold(ub(p));')); h('F_l2',L%'oub(p);'+R,CW,'step(); step(); fold(ub(p)); '+(PL%('owns ub(p);','step();'))[16:]+'unfold(ub(p));'); h('F_l3',L%'oub(p);'+R,CW,PL%('owns p[0..4];','fold(ub(p)); step(); unfold(ub(p));')); h('T_l4',L%'oub(p); if (i == 9) { break; } p[0] = 1;'+R,CW,PL%('','fold(ub(p)); step(); unfold(ub(p));')); h('F_l5',L%'t = p[0]; oub(p);'.replace('t = p[0]','c = p[0]')+' return 0;',CW,PL%('','step(); fold(ub(p)); step(); unfold(ub(p));'))
h('F_w1','oub(p);'+R,'consumes ub4(p); ','unfold(ub4(p)); fold(ub(p)); step(); unfold(ub(p));'); h('F_w2','p[0] = 1; ou4(p);'+R,'consumes ub4(p); ','with (ub4(p)) { step(); } step(); unfold(ub4(p));')
h('F_loc','unsigned char x; x = 1; oub(&x); return x;','','step(); step(); fold(ub(&x)); step(); unfold(ub(&x));'); h('F_locarr','unsigned char x[4]; memset(x, 0, 4); ou4(x); return x[2];','','step(); step(); fold(ub4(x)); step(); unfold(ub4(x));'); h('F_int','int x; x = 5; oib(&x); return x;','','step(); step(); fold(ibu(&x)); step(); unfold(ibu(&x));'); h('F_int2','int x; x = 5; oib(&x); return 0;','','step(); step(); fold(ibu(&x)); step(); unfold(ibu(&x)); have defined(x) by close();')
h('F_cp','oub(q); memcpy(p, q, 4);'+R,'consumes uninitialized(p[0..4]); consumes q[0..4]; ','fold(ub(q)); step(); unfold(ub(q));'); h('T_cp','oub(q); memcpy(p, q + 1, 3);'+R,'consumes uninitialized(p[0..4]); consumes q[0..4]; ','fold(ub(q)); step(); unfold(ub(q));'); h('F_al','oub(q); return p[1];',CW+'requires q == p + 1; ','fold(ub(q)); step(); unfold(ub(q));'); h('F_al2','oub(q); return p[1];',CW+'requires q == p + 1; ','fold(ub(p + 1)); step(); unfold(ub(p + 1));')
h('F_sym','oub(p + n); return p[c];',CW+'requires 0 <= n and n < 4 and 0 <= c and c < 4; ','fold(ub(p + n)); step(); unfold(ub(p + n));'); h('F_mem','memset(p, 7, 4); ou4(p); return p[3];',CW,'step(); fold(ub4(p)); step(); unfold(ub4(p));')
h('T_nocall','lu(q);'+R,CW+'owns uninitialized(q[0..1]); ','fold(ub(p)); step(); unfold(ub(p));'); h('T_beside','oub(p); return p[1];',CW,'fold(ub(p)); step(); unfold(ub(p));')
# whole program: the callee is verified as well
g('F_whole','unsigned char x; x = 1; g(&x); return x;','','step(); step(); fold(ub(&x)); step(); unfold(ub(&x));',ret='int32',extra='void g(unsigned char *p) { un(p); }\n',hx='void g(uint8* p) { owns ub(p); ensures 0 == 0; } by { unfold(ub(p)); step(); fold(ub(p)); step_until(function.exit); close(); }\n'); g('F_whole2','unsigned char x; x = 1; g(&x); return x;','','step(); step(); fold(ub(&x)); step(); unfold(ub(&x));',ret='int32',extra='void g(unsigned char *p) { p[0] = 1; un(p); }\n',hx='void g(uint8* p) { owns ub(p); ensures 0 == 0; } by { unfold(ub(p)); step(); step(); fold(ub(p)); step_until(function.exit); close(); }\n')
