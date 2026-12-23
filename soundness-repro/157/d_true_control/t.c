void set(int *p) { *p = 0; }
int f(int *p) { set(p); return *p; }
