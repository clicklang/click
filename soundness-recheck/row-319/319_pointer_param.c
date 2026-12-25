void take(int *p); void give(int *p);
int f(int *y) { *y = 1; take(y); give(y); return *y; }
