union U1 { short f[3]; unsigned int g; };
struct S3 { signed char f[1]; unsigned int g[1]; };
struct S2 { unsigned char f[2]; _Bool g[3]; struct S3 h[3]; };
struct S0 { union U1 f; unsigned long g; struct S2 h[2]; };
int f(struct S0 *s) {
    s->h[0].h[1].g[0] = -1;
    s->h[1].g[2] = 1;
    s->h[0].f[0] = 255;
    return s->h[1].g[0];
}
