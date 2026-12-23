#include <stdbool.h>
struct s { bool b; int x; };
void set(struct s *p) { p->b = true; }
int f(int c) {
    struct s a; struct s d;
    a.b = false; a.x = 1; d.b = false; d.x = 2;
    set(&a);
    d = a;
    int r = d.b;
    return r;
}
