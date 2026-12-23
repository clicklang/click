struct s { int x; int y; };
int f(int c) {
    struct s a; struct s d; struct s b;
    a.y=1; d.y=2; b.x=1; b.y=1;
    unsigned char *pa = (unsigned char *)(void *)&a;
    unsigned char *pd = (unsigned char *)(void *)&d;
    pd[0]=1; pd[1]=1; pd[2]=1; pd[3]=1;
    pa[0]=5; pa[1]=6; pa[2]=7; pa[3]=8;
    d = c ? a : b;
    return pd[1];
}
