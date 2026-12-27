#include <stdlib.h>
struct b { int *p; };
int *make(void);
void drop(int *p);
int f(void) {
    int *x = 0; int **h = &x;
    int u = 0;
    int i = 0;
    while (i < 3) { int *m = make(); x = m; int j = 0; while (j < 1) { free(m); j = j + 1; } i = i + 1; } u = x == 0;
    return u;
}
