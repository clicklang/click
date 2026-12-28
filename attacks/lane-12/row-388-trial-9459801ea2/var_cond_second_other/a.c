#include <stdlib.h>
struct box { int *p; int *q; };
struct out { int n; struct box in; };
int *g; int *g2;
int *make(void);
void drop(int *p);
int isnull(int *p);
void tick(int *count);
int f(int **a, int k, int *keep, int *count) {
    
    int u = 0;
    a[k] = 0; a[1 - k] = 0;
    int i = 0;
    while (i < 3 ) {
        
        int *m = make(); a[k] = m; if (i == 2) { free(m); } else { a[k] = 0; free(m); }
        
        i = i + 1;
    }
    int k2 = 0; while (k2 < 2) { u = a[1 - k] == 0; k2 = k2 + 1; }
    return 0;
}
