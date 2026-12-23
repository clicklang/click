void set(int *p) { *p = 7; }
int f(int *p) { set(p); return *p; }
