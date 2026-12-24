struct s { int x; int y; };
int f(int i) {
    struct s v;
    v.x = 1;
    unsigned char *q = (unsigned char *)(void *)&v;
    int r = q[i];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
