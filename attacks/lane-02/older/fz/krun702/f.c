struct S2 { unsigned short f[1]; signed char g; signed char h; };
struct S1 { struct S2 f[3][2]; unsigned char g[2][3]; };
struct S0 { int f[3][1]; struct S1 g; short h[1][2]; };
int f(struct S0 *s, struct S0 *t) {
    t->g.f[1][1].g = 1;
    return t->g.f[1][1].f[0];
}
