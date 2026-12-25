void up01vf(int *q) { }
void end1(int *q) { }
int get1c(int *q) { return *q; }
int run(int *q) { *q = 42; up01vf(q); up01vf(q); end1(q); up01vf(q); up01vf(q); up01vf(q); return get1c(q); }
