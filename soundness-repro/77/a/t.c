struct s { int x; int y; };
int f(int *m) {
    struct s *a = (struct s *)(void *)m;
    struct s *b = (struct s *)(void *)(m + 1);
    m[0] = 1; m[1] = 2; m[2] = 3;
    *b = *a;
    return m[2];
}
