#include <stdbool.h>
struct s { bool b; int x; };
void set(struct s *p) { p->b = true; }
int f(int c) {
    struct s a; struct s b; struct s d;
    a.b = false; a.x = 1; b.b = false; b.x = 1; d.b = false; d.x = 2;
    set(&a);
    d = c ? a : b;
    int r = d.b;
    return r;
}
