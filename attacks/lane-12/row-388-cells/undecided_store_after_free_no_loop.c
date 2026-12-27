#include <stdlib.h>
int *make(void);
int f(int **a, int k, int n) {
    int u = 0;
    int i = 0;
    a[k] = 0; a[1 - k] = 0;
    int *m = make(); a[k] = m; free(m); a[1 - k] = 0; u = a[k] == 0;
    return u;
}
