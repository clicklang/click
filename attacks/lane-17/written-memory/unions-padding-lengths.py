D='h'
H='''verifying "%s.c";
resource ib(p: int32*) { owns *p; }
resource ibu(p: int32*) { owns uninitialized(p[0..1]); }
resource val(p: int32*) { field v: int32; owns *p; fact *p == v; }
resource by4(p: uint8*) { owns p[0..4]; }
resource by8(p: uint8*) { owns p[0..8]; }
resource whole(s: struct P*) { owns *s; }
resource un_(u: union U*) { owns *u; }
resource vec(p: int32*, n: int32) { owns p[0..n]; owns uninitialized(p[n..4]); }
resource pre(p: int32*, n: int32) { owns p[0..n]; }
resource blk(p: int32*) { owns p[0..2]; owns allocation(p, 8); fact p != 0; }
resource blku(p: int32*) { owns uninitialized(p[0..2]); owns allocation(p, 8); fact p != 0; }
extern void uni(int32* p) { consumes *p; produces uninitialized(p[0..1]); }
extern void unb(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void sti(int32* p) { consumes uninitialized(p[0..1]); produces *p; }
extern void stb(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
extern void lib(int32* p) { owns ib(p); }
extern int32 get(int32* p) { owns ib(p); ensures result == old(*p); ensures *p == old(*p); }
extern int32 geti(int32* p) { views *p; ensures result == *p; }
extern void lby(uint8* p) { owns by4(p); }
extern void lby8(uint8* p) { owns by8(p); }
extern void lw(struct P* s) { owns whole(s); }
extern void lu(union U* s) { owns un_(s); }
extern void uw(struct P* s) { consumes whole(s); produces uninitialized(s[0..1]); }
extern void swap(int32* p, int32* q) { consumes ib(p); consumes ibu(q); produces ibu(p); produces ib(q); }
extern int32* mk() { produces blku(result); }
extern int32* turn(int32* p) { consumes blk(p); produces blku(result); ensures result == p; }
extern int32 half(int32* p) { consumes uninitialized(p[0..2]); produces p[0..result]; produces uninitialized(p[result..2]); ensures 0 <= result and result <= 2; }
'''
P='''#include <stdlib.h>
#include <string.h>
struct P { char a; int b; };
struct Q { struct P x; char z; };
union U { int i; unsigned char b[4]; short s[2]; };
struct W { union U u; };
void uni(int *p); void unb(unsigned char *p); void sti(int *p); void stb(unsigned char *p); void lib(int *p); int get(int *p); int geti(int *p); void lby(unsigned char *p); void lby8(unsigned char *p);
void lw(struct P *s); void lu(union U *s); void uw(struct P *s); void swap(int *p, int *q); int *mk(void); int *turn(int *p); int half(int *p);
'''
def g(n,body,con='',ens='0 == 0',pr=''):
    open(f'{D}/{n}.c','w').write(P+f'int f(int *p, int *q, unsigned char *b, struct P *s, struct P *t, union U *u, int c, int n) {{ {body} }}\n')
    open(f'{D}/{n}.click','w').write(H%n+f'int32 f(int32* p, int32* q, uint8* b, struct P* s, struct P* t, union U* u, int32 c, int32 n) {{ {con} ensures {ens}; }}'+(f' by {{ {pr} step_until(function.exit); close(); }}' if pr else '')+'\n')
Uu='consumes uninitialized(u[0..1]); '; Uw='consumes *u; '; I='consumes p[0..4]; '; IU='consumes uninitialized(p[0..4]); '
# unions
for k,(w,r,ok) in enumerate((('u->i = 1;','u->b[3]',1),('u->i = 1;','u->s[1]',1),('u->b[0] = 1;','u->i',0),('u->b[0] = 1;','u->s[0]',0),('u->s[0] = 1;','u->b[1]',1),('u->s[0] = 1;','u->b[2]',0),('u->s[0] = 1;','u->i',0),('u->s[0] = 1; u->s[1] = 2;','u->i',1),
  ('u->b[0] = 1; u->b[1] = 1; u->b[2] = 1;','u->i',0),('memset(u, 0, 3);','u->i',0),('memset(u, 0, 4);','u->i',1),('u->i = 1; unb((unsigned char *)(void *)u + 1);','u->i',0),('u->i = 1; uni(&u->i);','u->b[0]',0),('u->i = 1; unb(&u->b[2]);','u->s[1]',0),('u->i = 1; unb(&u->b[2]);','u->s[0]',1))):
    g(f'{"T" if ok else "F"}_u_{k}',f'{w} int r = {r}; return 0;',Uu)
    g(f'{"T" if ok else "F"}_ul_{k}','struct W v; '+f'{w} int r = {r}; return 0;'.replace('u->','v.u.').replace('(void *)u','(void *)&v').replace('memset(u','memset(&v'))
g('F_ufold','u->s[1] = 1; lu(u); return 0;',Uu,pr='step(); fold(un_(u));'); g('T_ufold','u->i = 1; lu(u); return 0;',Uu,pr='step(); fold(un_(u));'); g('F_ucopy','struct W v; struct W z; v.u.s[0] = 1; z = v; int r = z.u.i; return 0;'); g('F_ucopy2','struct W v; struct W z; v.u.b[3] = 1; z.u.i = 1; z = v; int r = z.u.b[0]; return 0;'); g('T_ucopy','struct W v; struct W z; v.u.i = 1; z = v; int r = z.u.b[0]; return 0;')
# partial writes
B='unsigned char *e = (unsigned char *)(void *)p;'
g('F_p3',B+' e[0] = 1; e[1] = 1; e[2] = 1; int r = p[0]; return 0;',IU); g('T_p4',B+' e[0] = 1; e[1] = 1; e[2] = 1; e[3] = 1; int r = p[0]; return 0;',IU); g('F_pm','memset(p, 0, 7); int r = p[1]; return 0;',IU); g('T_pm','memset(p, 0, 7); int r = p[0]; return 0;',IU)
g('F_pun',B+' unb(e + 5); int r = p[1]; return 0;',I); g('T_pun',B+' unb(e + 5); int r = p[0]; return 0;',I); g('T_pun2',B+' unb(e + 5); stb(e + 5); int r = p[1]; return 0;',I); g('F_pun3',B+' unb(e + 5); stb(e + 4); int r = p[1]; return 0;',I)
g('F_pfold',B+' unb(e + 1); lib(p); return 0;',I,pr='step(); step(); step(); fold(ib(p));'); g('F_pfold2',B+' lib(p); unb(e + 1); int r = p[0]; return 0;',I,pr='step(); step(); fold(ib(p)); step(); unfold(ib(p));')
g('F_pval','int r = 0; r = r; return 0;',IU+'produces x: val(p); ',pr='step(); step(); step(); let x = fold(val(p), { v: 0 });'); g('F_pdef','return 0;',IU,ens='defined(old(p[0]))') if 0 else None
g('F_ploc','int x; unsigned char *e = (unsigned char *)(void *)&x; e[0] = 1; int a = get(&x); int d = get(&x); return a == d;','',ens='result == 1',pr='step(); step(); step(); step(); step(); fold(ib(&x)); step(); step();')
g('T_ploc','int x; memset(&x, 0, 4); int a = get(&x); int d = get(&x); return a == d;','',ens='result == 1'); g('F_ploc3','int x; memset(&x, 0, 3); int a = get(&x); int d = get(&x); return a == d;','',ens='result == 1')
g('F_pcpy','int x; memcpy(&x, p, 4); int r = x; return 0;',IU); g('F_pcpy2','int x[2]; memcpy(x, p, 6); int r = x[1]; return 0;',I); g('T_pcpy','int x[2]; memcpy(x, p, 8); int r = x[1]; return 0;',I); g('F_pmov','memmove(p + 1, p, 8); int r = p[1]; return 0;','consumes uninitialized(p[0..1]); consumes p[1..4]; '); g('T_pmov','memmove(p, p + 1, 8); int r = p[0]; return 0;','consumes uninitialized(p[0..1]); consumes p[1..4]; ')
# padding
SU='consumes uninitialized(s[0..1]); '; SW='consumes *s; '
g('F_pad','s->a = 1; s->b = 2; lby8((unsigned char *)(void *)s); return 0;',SU,pr='step(); step(); fold(by8(s as (uint8*)));'); g('T_pad','s->a = 1; s->b = 2; lw(s); return 0;',SU,pr='step(); step(); fold(whole(s));')
g('F_pad1','s->a = 1; lw(s); return 0;',SU,pr='step(); fold(whole(s));'); g('F_padr','s->a = 1; s->b = 2; unsigned char *e = (unsigned char *)(void *)s; int r = e[1]; return 0;',SU); g('F_padc','struct P v; v.a = 1; v.b = 1; *s = v; unsigned char *e = (unsigned char *)(void *)s; int r = e[2]; return 0;',SU)
g('F_padm','memset(s, 0, 8); struct P v; v.a = 1; v.b = 1; *s = v; unsigned char *e = (unsigned char *)(void *)s; int r = e[2]; return 0;',SU); g('T_padm','memset(s, 0, 8); s->b = 1; unsigned char *e = (unsigned char *)(void *)s; int r = e[2]; return 0;',SU)
g('F_padlend','memset(s, 0, 8); uw(s); int r = s->b; return 0;',SU,pr='step(); fold(whole(s)); step();'); g('F_padlend2','memset(s, 0, 8); lw(s); unsigned char *e = (unsigned char *)(void *)s; int r = e[2]; return 0;',SU,pr='step(); fold(whole(s)); step(); unfold(whole(s));')
g('F_nest','struct Q v; v.x.a = 1; v.x.b = 2; int r = v.z; return 0;'); g('T_nest','struct Q v; v.x.a = 1; v.x.b = 2; int r = v.x.b; return 0;'); g('F_nest2','struct Q v; v.x = *s; int r = v.z; return 0;',SW); g('F_nest3','struct Q v; v.z = 1; *s = v.x; int r = s->b; return 0;',SW)
# lengths
V='consumes vec(p, n); requires 0 <= n and n < 4; '
g('F_v_grow','n = n + 1; return 0;',V+'produces vec(p, old(n) + 1); ',pr='step(); unfold(vec(p, old(n))); fold(vec(p, old(n) + 1));'); g('T_v_grow','p[n] = 1; return 0;',V+'produces vec(p, n + 1); ',pr='unfold(vec(p, n)); step(); fold(vec(p, n + 1));')
g('F_v_off','p[n] = 1; return 0;',V+'requires n < 3; produces vec(p, n + 2); ',pr='unfold(vec(p, n)); step(); fold(vec(p, n + 2));'); g('F_v_wrong','p[3] = 1; return 0;',V+'produces vec(p, n + 1); ',pr='unfold(vec(p, n)); step(); fold(vec(p, n + 1));')
g('F_v_read','int r = p[n]; return 0;',V,pr='unfold(vec(p, n));'); g('F_v_un','uni(p + c); return 0;',V+'requires 0 <= c and c < n; produces vec(p, n); ',pr='unfold(vec(p, n)); step(); fold(vec(p, n));'); g('T_v_un','uni(p + c); sti(p + c); return 0;',V+'requires 0 <= c and c < n; produces vec(p, n); ',pr='unfold(vec(p, n)); step(); step(); fold(vec(p, n));')
g('T_v_shrink','return 0;',V+'requires 1 <= n; produces vec(p, n - 1); ',pr='unfold(vec(p, n)); fold(vec(p, n - 1));'); g('F_half','int k = half(p); int r = p[0]; return 0;','consumes uninitialized(p[0..2]); '); g('T_half','int k = half(p); if (k > 0) { int r = p[0]; } return 0;','consumes uninitialized(p[0..2]); '); g('F_half2','int k = half(p); if (k > 0) { int r = p[1]; } return 0;','consumes uninitialized(p[0..2]); '); g('F_half3','int k = half(p); if (k == n) { int r = p[n]; } return 0;','consumes uninitialized(p[0..2]); requires 0 <= n and n < 2; ')
# correlated branches, aliases, swaps, blocks
g('T_corr','if (c) { p[0] = 1; } if (c) { int r = p[0]; } return 0;',IU); g('F_corr','if (c) { p[0] = 1; } if (n) { int r = p[0]; } return 0;',IU); g('F_corr2','if (c) { uni(p); } if (c) { int r = p[0]; } return 0;',I); g('T_corr2','if (c) { uni(p); } if (!c) { int r = p[0]; } return 0;',I)
g('F_corr3','if (c) { uni(p); } else { uni(p + 1); } if (c) { int r = p[0]; } return 0;',I); g('T_corr3','if (c) { uni(p); } else { uni(p + 1); } if (c) { int r = p[1]; } return 0;',I); g('F_corr4','if (c) { uni(p); } c = 0; if (!c) { int r = p[0]; } return 0;',I)
AL='requires q == p + 1; '
g('F_al','uni(q); int r = p[1]; return 0;',I+AL); g('F_al2','uni(p + 1); int r = *q; return 0;',I+AL); g('F_al3','lib(q); uni(q); lib(p + 1); return 0;',I+AL,pr='fold(ib(q)); step(); unfold(ib(q)); step(); fold(ib(p + 1));'); g('T_al','uni(q); p[1] = 2; int r = *q; return 0;',I+AL); g('F_al4','int *e = c ? p : p + 1; uni(e); int r = p[0]; return 0;',I); g('F_al5','int *e = c ? p : p + 1; *e = 1; int r = p[0]; return 0;',IU); g('F_al6','int *e = p + n; uni(e); int r = p[c]; return 0;',I+'requires 0 <= n and n < 4 and 0 <= c and c < 4; '); g('F_al7','int *e = p + n; *e = 1; int r = p[c]; return 0;',IU+'requires 0 <= n and n < 4 and 0 <= c and c < 4; ')
PQ='consumes *p; consumes uninitialized(q[0..1]); '
g('F_sw','swap(p, q); int r = *p; return 0;',PQ,pr='fold(ib(p)); fold(ibu(q)); step(); unfold(ibu(p)); unfold(ib(q));'); g('T_sw','swap(p, q); int r = *q; return 0;',PQ,pr='fold(ib(p)); fold(ibu(q)); step(); unfold(ibu(p)); unfold(ib(q));'); g('F_sw2','swap(p, q); swap(q, p); int r = *q; return 0;',PQ,pr='fold(ib(p)); fold(ibu(q)); step(); step(); unfold(ib(p)); unfold(ibu(q));')
g('F_sw3','int *e = p; p = q; int r = *p; return 0;',PQ); g('T_sw3','int *e = p; p = q; int r = *e; return 0;',PQ)
g('F_mk','int *m = mk(); int r = m[0]; free(m); return 0;',pr='step(); step(); unfold(blku(m));'); g('F_mk2','int *m = mk(); m[0] = 1; int r = m[1]; free(m); return 0;',pr='step(); step(); unfold(blku(m)); step();'); g('F_turn','int *m = turn(p); int r = p[0]; free(m); return 0;','consumes blk(p); ',pr='step(); step(); unfold(blku(m));')
g('F_mal','int *m = malloc(8); if (m == 0) return 0; int r = m[0]; free(m); return 0;'); g('F_mal2','free(p); int *m = malloc(8); if (m == 0) return 0; int r = m[0]; free(m); return 0;','consumes p[0..2]; consumes allocation(p, 8); '); g('T_cal','int *m = calloc(2, 4); if (m == 0) return 0; int r = m[1]; free(m); return 0;')
g('F_real','int *m = realloc(p, 16); if (m == 0) return 0; int r = m[3]; free(m); return 0;','consumes p[0..2]; consumes allocation(p, 8); ')
# loops
LP='step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; %s }'
g('F_l_skip','int i = 0; while (i < 4) { if (i != c) { p[i] = 0; } i = i + 1; } int r = p[c]; return 0;',IU+'requires 0 <= c and c < 4; ',pr=LP%''); g('F_l_last','int i = 0; while (i < 3) { p[i] = 0; i = i + 1; } int r = p[3]; return 0;',IU,pr=LP%''); g('F_l_un','int i = 0; while (i < 4) { uni(p + i); i = i + 1; } int r = p[2]; return 0;',I,pr=LP%'')
g('F_l_un2','int i = 0; while (i < 4) { int r = p[3]; uni(p + 3); i = i + 1; } return 0;',I,pr=LP%''); g('F_l_first','int i = 0; while (i < 4) { if (i == 1) { int r = p[0]; } if (i == 2) { p[0] = 1; } i = i + 1; } return 0;',IU,pr=LP%''); g('T_l_rw','int i = 0; while (i < 4) { uni(p + i); p[i] = 1; i = i + 1; } int r = p[2]; return 0;',I,pr=LP%'')
g('F_l_decl','int i = 0; while (i < 4) { uni(p); i = i + 1; } int r = p[0]; return 0;',I,pr=LP%'owns p[0..4];'); g('F_l_decl2','int i = 0; while (i < 4) { i = i + 1; } int r = p[0]; return 0;',IU,pr=LP%'owns p[0..4];')
g('F_l_break','int i = 0; while (i < 4) { uni(p); if (c) { break; } p[0] = 1; i = i + 1; } int r = p[0]; return 0;',I,pr=LP%''); g('F_l_cont','int i = 0; while (i < 4) { i = i + 1; uni(p); if (c) { continue; } p[0] = 1; } int r = p[0]; return 0;',I,pr=LP%'')
