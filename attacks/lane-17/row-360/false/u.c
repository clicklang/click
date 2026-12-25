#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) {
    int a;
    drop(s);
    a = *s;
    spin(s);
    return a;
}
void wrap(int *p) { *p = 1; f(p); free(p); }
int run(void) {
    int *p = malloc(4);
    if (p == 0) { return 0; }
    wrap(p);
    return 0;
}
