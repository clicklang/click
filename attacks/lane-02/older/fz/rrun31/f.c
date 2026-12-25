void up01c(int *q) { }
void down10(int *q) { }
void up12vf(int *q, int *z2) { }
void up23vf(int *q, int *z2, int g) { }
int get3v(int *q, int *z2, int g) { return *q; }
int run(int *q, int *z2, int g) { *z2 = 0; *q = 42; up01c(q); down10(q); up01c(q); up12vf(q, z2); up23vf(q, z2, g); down10(q); return get3v(q, z2, g); }
