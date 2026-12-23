void put(int *p); void get(int *p);
int f(void) { int x = 0; put(&x); get(&x); return x; }
