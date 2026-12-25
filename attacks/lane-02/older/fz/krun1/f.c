struct S1 { unsigned short f; unsigned char g[3][3]; };
struct S0 { unsigned long f[3][1]; struct S1 g; };
int f(struct S0 *s, struct S0 *t) {
    t->g.g[0][2] = 0;
    return t->g.g[0][1];
}
