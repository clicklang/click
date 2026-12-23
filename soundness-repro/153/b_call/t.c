int *same(int *p) { return p; }
void fill(int *p) { p[0] = 7; p[1] = 7; }
int f(int *m) {
  int x[2]; x[0] = 1; x[1] = 1; int *a = same(x);
  int i; i = 0; while (i < 2) { fill(a); i = i + 1; }
  return x[1];
}
