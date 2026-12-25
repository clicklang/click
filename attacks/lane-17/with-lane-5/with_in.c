void g(unsigned char *p, unsigned long n) { }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned long n) {
    unsigned char *z;
    unsigned char c;
    z = qq[0];
    g(p, n);
    c = z[0];
    return 0;
}
