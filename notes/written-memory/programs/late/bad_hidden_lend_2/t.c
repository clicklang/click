int h(int *p) { return *p; }
int g(int **s, int n) { if (n <= 0) return 0; return h(*s); }
