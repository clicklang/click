void g(unsigned char *p, unsigned long n) { }
int h(const unsigned char *q, unsigned long n) { return q[0] * 0; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned long n) {
    unsigned char *z;
    z = qq[0];
    g(p, n);
    h(z, n);
    g(p, n);
    return 0;
}
