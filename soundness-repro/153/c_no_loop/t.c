#include <string.h>
int *same(int *p) { return p; }
int f(int *m) {
  int x[2]; x[0] = 1; x[1] = 1; int *a = same(x);
  memset(a, 0, 8);
  return x[1];
}
