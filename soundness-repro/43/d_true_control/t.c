struct s { int b; int x; };
int f(int c) {
    struct s a; struct s b; struct s d;
    a.b = 1; a.x = 1; b.b = 0; b.x = 1; d.b = 0; d.x = 2;
    d = c ? a : b;
    int r = d.b;
    return r;
}
