#include <stdlib.h>
struct box { int *p; int *q; };
struct out { int n; struct box in; };
int *g; int *g2;
int *make(void);
void drop(int *p);
int isnull(int *p);
void tick(int *count);
int f(int *keep, int *count) {
    int *x = 0; int *y = 0; int **h = &x; int **h2 = &y;
    int u = 0;
    int i = 0;
    while (i < 3 ) {
        
        int *m = make(); (*h) = m; int j = 0; while (j < 1) { free(m); j = j + 1; }
        
        i = i + 1;
    }
    int *d = (*h2); u = d == 0;
    return 0;
}
