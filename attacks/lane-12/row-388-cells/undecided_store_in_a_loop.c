#include <stdlib.h>
int *make(void);
int f(int **a, int k, int n) {
    int u = 0;
    int i = 0;
    a[k] = 0; a[1 - k] = 0;
    while (i < 3) {
        int *m = make(); a[k] = m; a[1 - k] = 0; free(m);
        i = i + 1;
    }
    u = a[k] == 0;
    return u;
}
