void set(int *q) { *q = 9; }
int f(int n) {
    int *p;
    if (1) { int x = 7; p = &x; if (n) { return 7; } }
    if (1) { int y = 1; set(&y); }
    return *p;
}
