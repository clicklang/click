int *find(int *b, int n);
int f(int *b, int n) { return find(b, n) == b + n; }
