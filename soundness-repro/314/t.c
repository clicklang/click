int same(const unsigned char *s, const unsigned char *r) { return s == r; }
int run(void) { const unsigned char *p = (const unsigned char *)"ab"; const unsigned char *q = (const unsigned char *)"ab"; return same(p, q); }
