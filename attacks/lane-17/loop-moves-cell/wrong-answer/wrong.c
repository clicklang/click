struct s { int *d; };
void attach(struct s *h, int *p);
void set7(struct s *h);
int f(struct s *h, int *p) {
    int i = 0;
    int v = 0;
    while (i < 1) { i = i + 1; attach(h, p); }
    *p = 5;
    set7(h);
    v = *p;
    return v;
}
