struct s { unsigned char c; int x; };
int f(void) {
    unsigned char *p; unsigned char *q;
    struct s d; struct s e;
    p = (unsigned char *)(void *)&d; q = (unsigned char *)(void *)&e;
    p[0]=0;p[1]=0;p[2]=0;p[3]=0; d.x = 0;
    q[0]=1;q[1]=1;q[2]=1;q[3]=1; e.x = 1;
    d = e;
    return p[1];
}
