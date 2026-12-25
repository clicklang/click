int *get(int *p); void put(int *p);
int f(int *p) { *p = 1; put(p); int *q = get(p); return *p; }
