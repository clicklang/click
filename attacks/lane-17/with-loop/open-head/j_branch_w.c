void take(int *p);
int f(int *p, int *q, int n) { if (n) { take(p); } *p = 1; return 0; }
