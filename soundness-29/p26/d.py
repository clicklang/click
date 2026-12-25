import a; from a import *; C=a.C; C.clear()
RC='#include <string.h>\nstruct rc { char c; int x; };\nvoid cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }\n'
RK='void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }\n'
FC='void t8(unsigned char *q) { }\nvoid f(unsigned char *o, struct rc *d, const struct rc *s) { %s }\n'
FK='void t8(uint8* q) { owns q[0..8]; }\nvoid f(uint8* o, struct rc* d, const struct rc* s) { owns o[0..8]; views *s; requires o == (d as (uint8*)); requires aligned(d, 4); }\n'
TOP='int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; int i = 0; %s b.c = 1; b.x = 2; f(p, &a, &b); int r = 0; int y = p[1]; if (y == 3) { r = r + 1; } if (y != 3) { r = r + 1; } return r; }\n'
IN=' '.join('p[%d] = 0;'%i for i in range(8))
TK='int32 top() { ensures result == 1; }\n'
A('F_top',RC+FC%'cp(d, s);'+TOP%IN,RK+FK+TK,False); A('F_top2',RC+FC%'cp(d, s); t8(o);'+TOP%IN,RK+FK+TK,False)
A('T_top',RC+FC%'t8(o);'+TOP%IN,RK+FK+TK,False)
TD='int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; %s b.c = 1; b.x = 2; %s int y = p[1]; int r = 0; if (y == 3) { r = r + 1; } if (y != 3) { r = r + 1; } return r; }\n'
A('F_dir',RC+TD%(IN,'cp(&a, &b);'),RK+TK,False); A('F_dir2',RC+'void t8(unsigned char *q) { }\n'+TD%(IN,'cp(&a, &b); t8(p);'),RK+'void t8(uint8* q) { owns q[0..8]; }\n'+TK,False)
if __name__=='__main__':
    for n,ok,m in T(3).map(go,C): print(n,'ok' if ok else 'REF '+m)
