void lend(int *q) { }
void wrap(int *z, int *q) { }
int get(int *z, int *q) { return *q; }
void set(int *q) { *q = 7; }
int run(int *z, int *q) { *z = 0; *q = 42; lend(q); wrap(z, q); set(q); return get(z, q); }
