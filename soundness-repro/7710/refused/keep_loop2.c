struct s { int *d; };
void op(int *p);
int lp(struct s *h, int *p, int n) {
    int i = 0;
    while (i < n) { op(p); i = i + 1; }
    return 0;
}
