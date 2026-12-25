import d; from d import *; C=d.C; C.clear()
IN0=IN
def V(n,tail,en,init=IN0): 
    t='int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; %s b.c = 1; b.x = 2; f(p, &a, &b); %s }\n'%(init,tail)
    A(n,RC+FC%'cp(d, s);'+t,RK+FK+'int32 top() { ensures %s; }\n'%en,False)
V('F_v1','int y = p[1]; int r = 0; if (y < 100) { r = 1; } if (y >= 100) { r = r + 2; } if (r == 3) { return 9; } if (r == 0) { return 8; } return 1;','result == 1')
V('F_v2','unsigned int y = p[1]; return (int)((y * 2) & 1);','result == 0')
V('F_v3','int y = p[1]; int z = p[1]; if (y != z) { return 1; } if (y == 7) { z = 8; } if (z == 7) { return 2; } return 0;','result == 0')
V('F_v4','int y = p[1] + 1; if (y == 0) { return 1; } return 0;','result == 0'); V('F_v5','int y = p[1]; int t = y; int r = 1; if (t > 10) { r = 0; } if (y > 10) { r = r + 1; } return r;','result == 1')
V('F_v6','int y = p[1]; int r = 0; int i = 0; while (i < 2) { if (y == 0) { r = r + 1; } if (y != 0) { r = r + 1; } i = i + 1; } return r;','0 == 0')
V('F_v7','int y = p[1]; int z = p[2]; int r = 0; if (y < z) { r = r + 1; } if (z <= y) { r = r + 1; } return r;','result == 1')
V('F_v8','int y = p[1]; return y - y / 2 - (y + 1) / 2 + 1;','result == 1')
if __name__=='__main__':
    for n,ok,m in T(3).map(go,C): print(n,'ok' if ok else 'REF '+m)
