import e; from e import *; C=e.C; C.clear()
DF='extern int32 df(int32 a, int32 b) { ensures (a == b) implies result == 0; }\n'
A('F_w1','int df(int a, int b);\n'+RC+FC%'cp(d, s);'+'int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; %s b.c = 1; b.x = 2; f(p, &a, &b); int y = p[1]; int r = df(y, y); return r; }\n'%IN,DF+RK+FK+'int32 top() { ensures result == 0; }\n',False)
A('F_w2','int df(int a, int b);\n'+RC+FC%'cp(d, s);'+'int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; %s b.c = 1; b.x = 2; f(p, &a, &b); int y = p[1]; int q = y + 5; int r = df(y + 5, q); return r; }\n'%IN,DF+RK+FK+'int32 top() { ensures result == 0; }\n',False)
if __name__=='__main__':
    for n,ok,m in T(3).map(go,C): print(n,'ok' if ok else 'REF '+m)
