Row 115 before/after (lane 5, 21:02 UTC 12-24)
int g(const unsigned char *q, unsigned long k, unsigned long m) { return 0; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long k, unsigned long m) { return g(z, k, m); }

int32 g(const uint8* q, uint64 k, uint64 m) { requires k <= m; views q[k..m]; ensures result == 0; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 k, uint64 m) {
    owns pp[0..1]; requires qq == pp; requires pp[0] == p; requires z == qq[0];
    requires k == 4; requires m == 6;
    owns uninitialized(p[0..4]); owns p[4..6]; ensures result == 0;
}
Before: verifies, and also with k == 3 (false). After: k == 3 refused; k == 4 needs
by { have z == p by close(); step_until(function.exit); close(); }
Not recoverable: requires 4 <= k and k <= m and m <= 6 instead of the constants.
305 = +37/-6; 115 = +168/-17 on top.
