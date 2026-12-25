int *get(void); void put(int *p);
int f(void) { int *p = get(); *p = 1; put(p); int *q = get(); return *q; }
