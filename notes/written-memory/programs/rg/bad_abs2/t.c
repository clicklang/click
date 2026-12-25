void take(int *q);  void back(int *q);
int f(int *p, int *z) { *p = 1; take(p); back(z); return *p; }
