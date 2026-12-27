int rd(const int *p);
int two(int *p, const int *q);
int take(int *p, const int *q);
int both(const int *p, const int *q);
void done(int *p);
int c1(int *p) { return rd(p); }
int c2(int *p) { return two(p, p); }
int c3(int *p) { return take(p, p); }
int c4(int *p) { return both(p, p); }
int c5(int *p) { rd(p); done(p); return rd(p); }
int c6(int *p) { *p = 1; rd(p); return *p; }
int c7(int *p) { return two(p, p + 1); }
int c8(int *p) { rd(p); return p[1]; }
