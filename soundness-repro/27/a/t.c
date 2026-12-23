#define ID(x) x
int f(void){ int n = 1;
#define n (n+1)
return ID(n); }
