int f(unsigned char *p, unsigned char *z, int i) {
 int r = z[1]; int k = 0;
 if (r < 5) { k = k + 1; }
 if (r >= 5) { k = k + 1; }
 return k; }
int main(void) { unsigned char a[4]; return f(a, a, 0); }
