#include <stdlib.h>
struct b { int *p; };
int *make(void);
void drop(int *p);
int f(int **h) {
    
    int u = 0;
    int i = 0;
    int *m = make(); *h = m; int j = 0; while (j < 1) { free(m); j = j + 1; } u = *h == 0;
    return u;
}
